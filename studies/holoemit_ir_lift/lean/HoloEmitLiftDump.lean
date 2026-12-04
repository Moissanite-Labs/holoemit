import HoloEmitLift

open HoloEmitLift

def main (args : List String) : IO UInt32 := do
  match args with
  | ["tier1_sm90"] =>
    IO.print (renderTier1PTXModule .sm90 [
      ("holo_tier1_quant_scale_shift_s8", quantScaleShiftPhys 8),
      ("holo_a16_folded_parity_compat", a16FoldedParityPhys)
    ])
    return 0
  | ["tier1_sm120"] =>
    IO.print (renderTier1PTXModule .sm120 [
      ("holo_tier1_quant_scale_shift_s8", quantScaleShiftPhys 8),
      ("holo_a16_folded_parity_compat", a16FoldedParityPhys)
    ])
    return 0
  | ["wht_h4_sm90"] =>
    IO.print (renderWHTPTXKernel .sm90 "holo_wht_h4_bfly" 2)
    return 0
  | ["wht_h8_sm90"] =>
    IO.print (renderWHTPTXKernel .sm90 "holo_wht_h8_bfly" 3)
    return 0
  | ["wht_h16_sm90"] =>
    IO.print (renderWHTPTXKernel .sm90 "holo_wht_h16_bfly" 4)
    return 0
  | ["wht_h32_sm90"] =>
    IO.print (renderWHTPTXKernel .sm90 "holo_wht_h32_bfly" 5)
    return 0
  | ["wht_u64_sm90"] =>
    IO.print (renderWHTPTXKernel .sm90 "holo_wht_u64_tiled" 6)
    return 0
  | ["wht_u64_sm120"] =>
    IO.print (renderWHTPTXKernel .sm120 "holo_wht_u64_tiled" 6)
    return 0
  | _ =>
    IO.eprintln "usage: holoemit-lift-dump [tier1_sm90|tier1_sm120|wht_h4_sm90|wht_h8_sm90|wht_h16_sm90|wht_h32_sm90|wht_u64_sm90|wht_u64_sm120]"
    return 1
