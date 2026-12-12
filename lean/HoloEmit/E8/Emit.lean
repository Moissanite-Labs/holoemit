import HoloEmit.E8.Schedule
import HoloEmit.E8.Wire
import HoloEmit.E8.Cell

/-!
Render the same allocated schedule that execute_lowered evaluates.
The outer loops are unrolled to keep all bit positions static. Both
entry points return the scaled integer numerator, before the outer float.
-/
namespace HoloEmit.E8

def symbol : Format → String
  | .sq4 => "sq4_e8y"
  | .sq2 => "sq2_e8y"

def z (v : VReg) : String := s!"z{(reg .avx v).val}"
def r (v : VReg) : String := s!"%r{(reg .ptx v).val}"

def shifts (f : Nat → Nat) : String :=
  "_mm512_setr_epi32(" ++ String.intercalate ", " ((List.range 16).map (toString ∘ f)) ++ ")"

def vectorInput (f : Format) (t : Nat) (dst : String) (src : Input) : List String :=
  let write := fun (e : String) => s!"    {dst} = {e};"
  let field := fun (load : String) (base : Nat) (shift : Nat → Nat) (mask : Nat) =>
    [write s!"_mm512_set1_epi32({load}(w + {base}))",
     write s!"_mm512_srlv_epi32({dst}, {shifts shift})",
     write s!"_mm512_and_si512({dst}, _mm512_set1_epi32({mask}))"]
  match src with
  | .weights =>
    [write s!"_mm512_broadcast_i64x4(_mm256_loadu_si256((const __m256i_u *)(w + {f.stripe t})))",
     write s!"_mm512_srlv_epi32({dst}, {shifts (f.shift t)})",
     write s!"_mm512_and_si512({dst}, _mm512_set1_epi8({f.center - 1}))"]
  | .activations => [write s!"_mm512_loadu_si512(x + {64*t})"]
  | .ones8 => [write "_mm512_set1_epi8(1)"]
  | .ones16 => [write "_mm512_set1_epi16(1)"]
  | .offset =>
    field (match f with | .sq4 => "load8" | .sq2 => "load32")
      (f.flagBase t) f.flagShift 1 ++
    [write s!"_mm512_sub_epi32({dst}, _mm512_set1_epi32({f.center}))"]
  | .scale =>
    field (match f with | .sq4 => "load16" | .sq2 => "load32")
      (f.scaleBase t) f.scaleShift f.scaleMask

def vectorStep (f : Format) (t : Nat) : Step → List String
  | .read d src => vectorInput f t (z d) src
  | .binary d op a b =>
    let name := match op with
      | .pairs => "maddubs_epi16"
      | .words => "madd_epi16"
      | .mul => "mullo_epi32"
      | .add => "add_epi32"
      | .dp4a => "unsupported"
    [s!"    {z d} = _mm512_{name}({z a}, {z b});"]

def vectorFunction (f : Format) : String :=
  let regs := (List.range (allocation .avx).maxRegs).map fun i => s!"z{i}"
  let body := (List.range 4).flatMap fun t => (schedule .avx).flatMap (vectorStep f t)
  String.intercalate "\n" <|
    [s!"int32_t {symbol f}(const uint8_t w[static {f.bytes}], const int8_t x[static 256]) \{",
     "    __m512i " ++ String.intercalate ", " regs ++ ";",
     s!"    {z 0} = _mm512_setzero_si512();"] ++ body ++
    [s!"    return _mm512_reduce_add_epi32({z 15});", "}\n"]

def scalarInput (f : Format) (t lane : Nat) (d : String) (src : Input) : List String :=
  let field := fun (kind : String) (off shift mask : Nat) =>
    [s!"  ld.global.{kind} {d}, [%rd1+{off}];",
     s!"  shr.u32 {d}, {d}, {shift};",
     s!"  and.b32 {d}, {d}, {mask};"]
  match src with
  | .weights =>
    field "u32" (f.stripe t + 4*(lane%8)) (f.shift t lane) ((f.center-1)*16843009)
  | .activations => [s!"  ld.global.u32 {d}, [%rd2+{64*t+4*lane}];"]
  | .ones8 => [s!"  mov.u32 {d}, 16843009;"]
  | .offset =>
    let b := f.flagShift lane
    field "u8" (f.flagBase t + b/8) (b%8) 1 ++ [s!"  sub.s32 {d}, {d}, {f.center};"]
  | .scale =>
    field "u8" (f.scaleBase t + f.scaleShift lane/8) 0 f.scaleMask
  | .ones16 => ["  unsupported;"]

def scalarStep (f : Format) (t lane : Nat) : Step → List String
  | .read d src => scalarInput f t lane (r d) src
  | .binary d op a b =>
    let args := s!"{r d}, {r a}, {r b}"
    match op with
    | .dp4a => [s!"  dp4a.u32.s32 {args}, 0;"]
    | .mul => [s!"  mul.lo.s32 {args};"]
    | .add => [s!"  add.s32 {args};"]
    | _ => ["  unsupported;"]

def scalarFunction (f : Format) : String :=
  let body := (List.range 4).flatMap fun t =>
    (List.range 16).flatMap fun lane => (schedule .ptx).flatMap (scalarStep f t lane)
  String.intercalate "\n" <|
    [s!".visible .entry {symbol f}(.param .u64 out, .param .u64 w, .param .u64 x)", ".maxnreg 31", "{",
     "  .reg .b32 %r<32>;", "  .reg .b64 %rd<3>;",
     "  ld.param.u64 %rd0, [out];", "  ld.param.u64 %rd1, [w];",
     "  ld.param.u64 %rd2, [x];", s!"  mov.u32 {r 0}, 0;"] ++ body ++
    [s!"  st.global.s32 [%rd0], {r 15};", "  ret;", "}\n"]

def emitPTX : String :=
  ".version 7.5\n.target sm_86\n.address_size 64\n\n" ++
    scalarFunction .sq4 ++ "\n" ++ scalarFunction .sq2

def preamble : String := r#"#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

static int32_t load8(const uint8_t *p) { return *p; }
static int32_t load16(const uint8_t *p) {
    uint16_t v;
    memcpy(&v, p, sizeof v);
    return v;
}
static int32_t load32(const uint8_t *p) {
    int32_t v;
    memcpy(&v, p, sizeof v);
    return v;
}

"#

def driver : String := r#"
#ifndef E8_LIBRARY
/* Records start with a single tag byte. Reject truncated and odd-parity
   records. The two computational entry points assume validated input. */
int main(void) {
    uint8_t w[144];
    int8_t x[256];
    int tag;
    while ((tag = getchar()) != EOF) {
        int32_t y[4];
        size_t count = 1;
        if (tag == 0) {
            int code = getchar();
            if (code == EOF) return 2;
            cell_decode((uint8_t)code, y);
            count = 4;
        } else {
            if (tag != 2 && tag != 4) return 2;
            size_t bytes = tag == 4 ? 144 : 84;
            if (fread(w, 1, bytes, stdin) != bytes ||
                fread(x, 1, sizeof x, stdin) != sizeof x) return 2;
            for (size_t k = tag == 4 ? 16 : 20; k < bytes; k += 8) {
                unsigned parity = 0;
                for (size_t j = 0; j < 8; ++j) parity ^= w[k+j];
                if (parity & (tag == 4 ? 0x11u : 0x55u)) return 3;
            }
            y[0] = tag == 4 ? sq4_e8y(w, x) : sq2_e8y(w, x);
        }
        if (fwrite(y, sizeof *y, count, stdout) != count) return 4;
    }
    return ferror(stdin) || fflush(stdout) != 0;
}
#endif
"#

def emitC : String :=
  preamble ++ vectorFunction .sq4 ++ "\n" ++ vectorFunction .sq2 ++ "\n" ++ Cell.emitC ++ driver

end HoloEmit.E8
