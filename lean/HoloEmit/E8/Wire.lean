import HoloEmit.E8.Bounds

/-!
Little-endian wire addressing. Each tile spans 64 activations in sixteen
consecutive groups of four. The first four bytes of a block hold an outer
floating scale that is never used by the inner integer dot product.
-/
namespace HoloEmit.E8

inductive Format where
  | sq4 | sq2

namespace Format

def bits : Format → Nat | .sq4 => 4 | .sq2 => 2
def center : Format → Nat | .sq4 => 16 | .sq2 => 4
def scaleMask : Format → Nat | .sq4 => 255 | .sq2 => 63
def payload : Format → Nat | .sq4 => 16 | .sq2 => 20
def bytes (f : Format) := f.payload + 32 * f.bits

def stripe (f : Format) (t : Nat) : Nat :=
  f.payload + 32 * (t * f.bits / 4)

def shift (f : Format) (t lane : Nat) : Nat :=
  (2*t + lane/8) * f.bits % 8

def scaleBase (f : Format) (t : Nat) := 4 + t*(8/f.bits)

def scaleShift (f : Format) (lane : Nat) := 8*(lane/(2*f.bits))

def flagBase (f : Format) (t : Nat) : Nat :=
  match f with
  | .sq4 => 12 + t
  | .sq2 => f.scaleBase t

def flagShift (f : Format) (lane : Nat) : Nat :=
  match f with
  | .sq4 => lane/2
  | .sq2 => f.scaleShift lane + 6 + (lane/2)%2

/-- Compare both tiled emitters with the linear bit positions in the wire
    specification. Also check every read extent, alignment of PTX word loads,
    and shift width. The entire 256-position domain is finite. -/
def addressOK (f : Format) (t lane j : Nat) : Bool :=
  let i := 64*t + 4*lane + j
  let digit := f.stripe t + 4*(lane%8) + j
  let group := i/8
  let expectedFlag := match f with
    | .sq4 => 12*8 + group
    | .sq2 => 8*(4 + group/2) + 6 + group%2
  Nat.beq digit (f.payload + 32*(i/(256/f.bits)) + i%32) &&
  Nat.beq (f.shift t lane) ((i/32 % (8/f.bits)) * f.bits) &&
  Nat.beq (8*f.flagBase t + f.flagShift lane) expectedFlag &&
  Nat.beq (8*f.scaleBase t + f.scaleShift lane) (8*(4 + group/f.bits)) &&
  Nat.ble (f.stripe t + 32) f.bytes && Nat.beq (f.stripe t % 4) 0 &&
  Nat.ble (f.scaleBase t + 8/f.bits) f.payload &&
  Nat.ble (f.flagBase t + (match f with | .sq4 => 1 | .sq2 => 4)) f.payload &&
  Nat.ble (f.shift t lane + f.bits) 8 &&
  Nat.blt (f.flagShift lane) 32 && Nat.ble (f.scaleShift lane + 8) 32 && Nat.blt i 256

set_option maxRecDepth 4096 in
theorem all_addresses (f : Format) :
    ∀ t : Fin 4, ∀ lane : Fin 16, ∀ j : Fin 4,
      f.addressOK t.val lane.val j.val = true := by
  cases f <;> decide

theorem block_bytes : sq4.bytes = 144 ∧ sq2.bytes = 84 := ⟨rfl, rfl⟩

/-- A local byte is interpreted as a low-bit field after logical shift. -/
def field (b : Fin 256) (pos mask : Nat) : Int :=
  Int.ofNat ((b.val >>> pos) % (mask+1))

def signedByte (b : Fin 256) : Int :=
  if Nat.blt b.val 128 then Int.ofNat b.val else Int.ofNat b.val - 256

set_option maxRecDepth 4096 in
theorem byte_inputs : ∀ b : Fin 256, -128 ≤ signedByte b ∧ signedByte b ≤ 127 := by
  decide

/-- All unsigned fields use contiguous low-bit masks after the shift.
The argument applies without assumptions on which plane is selected. -/
theorem field_bound (b : Fin 256) (pos mask : Nat) : Window 0 mask (field b pos mask) :=
  ⟨Int.natCast_nonneg _, int_ofNat_le_ofNat (Nat.le_of_lt_succ
    (Nat.mod_lt (b.val >>> pos) (Nat.succ_pos mask)))⟩

/-- The memory functions are arbitrary. Only the extents checked in
`all_addresses` are consulted in the 4-by-8 traversal. -/
def unpack (f : Format) (w x : Nat → Fin 256) : Tiles := fun t j =>
  let lane := 2*j
  let flag := f.flagShift lane
  { n := fun i =>
      let l := lane + i.val/4
      field (w (f.stripe t + 4*(l%8) + i.val%4)) (f.shift t l) (f.center-1)
    x := fun i => signedByte (x (64*t + 8*j + i.val))
    c := field (w (f.flagBase t + flag/8)) (flag%8) 1
    scale := field (w (f.scaleBase t + f.scaleShift lane/8)) 0 f.scaleMask }

theorem unpack_valid (f : Format) (w x : Nat → Fin 256) (t j : Nat) :
    (f.unpack w x t j).Valid (f.center-1) f.scaleMask :=
  ⟨fun _ => field_bound _ _ _, fun _ => byte_inputs _, field_bound _ _ _, field_bound _ _ _⟩

/-- Both lowering orders accept the entire numeric domain of the fields.
Parity is a separate lattice condition and is unnecessary for safety. -/
theorem wire_safe (f : Format) (w x : Nat → Fin 256) :
    let data := f.unpack w x
    let N := Int.ofNat f.center
    Partial (f.center-1) f.scaleMask 64 (ptxBlock N data 4 8) ∧ I32 (ptxBlock N data 4 8) ∧
    Partial (f.center-1) f.scaleMask 64 (avxBlock N data 4 8) ∧ I32 (avxBlock N data 4 8) := by
  have hd : f.center - 1 ≤ 15 := by cases f <;> decide
  have hs : f.scaleMask ≤ 255 := by cases f <;> decide
  have h := block_safe (f.unpack w x) hd hs
    (fun t _ j _ => f.unpack_valid w x t j)
  cases f <;> exact h

end Format
end HoloEmit.E8
