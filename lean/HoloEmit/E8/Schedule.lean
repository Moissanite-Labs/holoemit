import HoloEmit.RegAlloc
import HoloEmit.E8.Lattice

/-!
A step consumes four adjacent weights and their activations and updates
one i32 accumulator. Each vector step runs sixteen instances in parallel.
The instruction spine is shared by the interpreter, allocation and renderers.
-/
namespace HoloEmit.E8

inductive Target where
  | avx | ptx

inductive Input where
  | weights | activations | ones8 | ones16 | offset | scale

inductive Op where
  | pairs | words | dp4a | add | mul

inductive Step where
  | read (dst : VReg) (src : Input)
  | binary (dst : VReg) (op : Op) (left right : VReg)

def schedule (t : Target) : List Step :=
  [.read 1 .weights, .read 2 .activations, .read 3 .ones8] ++
  (match t with
    | .avx => [.read 4 .ones16,
        .binary 5 .pairs 1 2, .binary 6 .words 5 4,
        .binary 7 .pairs 3 2, .binary 8 .words 7 4]
    | .ptx => [.binary 6 .dp4a 1 2, .binary 8 .dp4a 3 2]) ++
  [.read 9 .offset, .binary 10 .mul 9 8, .binary 11 .add 6 6,
   .binary 12 .add 11 10, .read 13 .scale, .binary 14 .mul 13 12,
   .binary 15 .add 0 14]

/-- Erase opcodes only. The allocator uses the single definition and full
    source list. No modular bitwise semantics are used for arithmetic. -/
def Step.shape : Step → Insn VReg
  | .read d _ => .constU32 d 0
  | .binary d _ a b => .and32 d a b

def spine (t : Target) : HoloProg VReg :=
  ⟨[0], (schedule t).map Step.shape, 15⟩

def budget : Target → Nat
  | .avx => 5
  | .ptx => 4

def allocation (t : Target) : AllocMap :=
  match allocateZeroSpill (budget t) (spine t) with
  | .ok m => m
  | .error _ => ⟨[], 1, 0⟩

def reg (t : Target) (v : VReg) : PReg :=
  ((allocation t).lookup v).getD ptxScratchReg

/- The same register carries the accumulated value over every back edge.
    Registers above 4 remain available for addressing and unpacking. -/
set_option maxRecDepth 4096 in
theorem schedule_valid (t : Target) :
    checkValidAlloc (spine t) (allocation t) = true ∧
    (allocation t).spillCount = 0 ∧ (allocation t).maxRegs = budget t ∧
    (reg t 0).val = 0 ∧ (reg t 15).val = 0 := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

-- One fewer register fails at the point of maximum liveness.
set_option maxRecDepth 4096 in
theorem smaller_budget_rejected (t : Target) :
    allocateZeroSpill (budget t - 1) (spine t) = .error "SPILL_FORBIDDEN_BODY" := by
  cases t <;> rfl

structure Quad where
  a : Int
  b : Int
  c : Int
  d : Int

def Quad.dot (u v : Quad) : Int :=
  (u.a*v.a + u.b*v.b) + (u.c*v.c + u.d*v.d)

def Quad.sum (u : Quad) : Int := (u.a + u.b) + (u.c + u.d)

def scalar (v : Int) : Quad := ⟨v,0,0,0⟩

def readInput (n x : Quad) (delta scale : Int) : Input → Quad
  | .weights => n
  | .activations => x
  | .ones8 => ⟨1,1,1,1⟩
  | .ones16 => ⟨1,1,0,0⟩
  | .offset => scalar delta
  | .scale => scalar scale

def operate (u v : Quad) : Op → Quad
  | .pairs => ⟨u.a*v.a + u.b*v.b, u.c*v.c + u.d*v.d, 0, 0⟩
  | .words => scalar (u.a*v.a + u.b*v.b)
  | .dp4a => scalar (u.dot v)
  | .add => scalar (u.a + v.a)
  | .mul => scalar (u.a * v.a)

def runSteps (ρ : VReg → PReg) (input : Input → Quad)
    (st : PReg → Quad) : List Step → PReg → Quad
  | [] => st
  | i :: is =>
    let val := match i with
      | .read _ s => input s
      | .binary _ op l r => operate (st (ρ l)) (st (ρ r)) op
    runSteps ρ input
      (fun p => if Nat.beq p.val (ρ i.shape.defReg).val then val else st p) is

def executeFrom (t : Target) (n x : Quad) (delta scale acc : Int)
    (old : PReg → Quad) : Int :=
  (runSteps (reg t) (readInput n x delta scale)
    (fun p => if Nat.beq p.val 0 then scalar acc else old p)
    (schedule t) (reg t 15)).a

def execute (t : Target) (n x : Quad) (delta scale acc : Int) : Int :=
  executeFrom t n x delta scale acc (fun _ => scalar 0)

def lowered (n x : Quad) (delta : Int) : Int :=
  2 * n.dot x + delta * x.sum

-- A previous tile may leave arbitrary values in all temporary registers.
set_option maxRecDepth 4096 in
theorem execute_from_lowered (t : Target) (n x : Quad) (delta scale acc : Int)
    (old : PReg → Quad) :
    executeFrom t n x delta scale acc old = acc + scale * lowered n x delta := by
  cases t
  · change acc + scale * (
      (((n.a*x.a+n.b*x.b)*1+(n.c*x.c+n.d*x.d)*1) +
       ((n.a*x.a+n.b*x.b)*1+(n.c*x.c+n.d*x.d)*1)) +
       delta * ((1*x.a+1*x.b)*1+(1*x.c+1*x.d)*1)) = _
    unfold lowered Quad.dot Quad.sum
    rw [twice_int, int_mul_one, int_mul_one, int_mul_one, int_mul_one,
        int_one_mul, int_one_mul, int_one_mul, int_one_mul]
  · change acc + scale * (n.dot x + n.dot x +
      delta * ((1*x.a+1*x.b)+(1*x.c+1*x.d))) = _
    unfold lowered Quad.sum
    rw [twice_int, int_one_mul, int_one_mul, int_one_mul, int_one_mul]

theorem execute_lowered (t : Target) (n x : Quad) (delta scale acc : Int) :
    execute t n x delta scale acc = acc + scale * lowered n x delta :=
  execute_from_lowered t n x delta scale acc (fun _ => scalar 0)

theorem interchange (a b c d : Int) : (a+b)+(c+d) = (a+c)+(b+d) := by
  rw [int_add_assoc, ← int_add_assoc b, int_add_comm b c,
      int_add_assoc c, ← int_add_assoc]

theorem lane_identity (n x delta : Int) :
    (2*n + delta)*x = 2*(n*x) + delta*x := by
  rw [int_add_mul, int_mul_assoc]

theorem combine (a b c d delta : Int) :
    (2*a + delta*b) + (2*c + delta*d) = 2*(a+c) + delta*(b+d) := by
  rw [interchange, ← int_mul_add, ← int_mul_add]

def Quad.affine (u : Quad) (δ : Int) : Quad :=
  ⟨2*u.a+δ, 2*u.b+δ, 2*u.c+δ, 2*u.d+δ⟩

theorem quad_identity (n x : Quad) (delta : Int) :
    (n.affine delta).dot x = lowered n x delta := by
  change ((2*n.a+delta)*x.a + (2*n.b+delta)*x.b) +
         ((2*n.c+delta)*x.c + (2*n.d+delta)*x.d) = _
  rw [lane_identity, lane_identity, lane_identity, lane_identity,
      combine, combine, combine]
  rfl

def low (n : Octet) : Quad := ⟨n i0,n i1,n i2,n i3⟩
def high (n : Octet) : Quad := ⟨n i4,n i5,n i6,n i7⟩
def dot8 (n x : Octet) := sum8 (fun i => n i * x i)

theorem dot_identity (n x : Octet) (N c : Int) :
    dot8 (decode N c n) x = 2 * dot8 n x + (c - N) * sum8 x := by
  change ((low n).affine (c-N)).dot (low x) +
         ((high n).affine (c-N)).dot (high x) = _
  rw [quad_identity, quad_identity]
  exact combine _ _ _ _ _

/-- Semantic contract on physical registers for a complete group.
    Neither parity nor input bounds are needed for the integer identity. -/
theorem execute_group (t : Target) (n x : Octet) (N c scale acc : Int) :
    execute t (high n) (high x) (c-N) scale
      (execute t (low n) (low x) (c-N) scale acc) =
      acc + scale * dot8 (decode N c n) x := by
  rw [execute_lowered, execute_lowered, int_add_assoc, ← int_mul_add,
      ← quad_identity, ← quad_identity]
  rfl

end HoloEmit.E8
