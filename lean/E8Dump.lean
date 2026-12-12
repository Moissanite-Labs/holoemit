import HoloEmit.E8

open HoloEmit.E8

def main (args : List String) : IO UInt32 := do
  match args with
  | ["c"] => IO.print emitC
  | ["ptx"] => IO.print emitPTX
  | _ =>
    IO.eprintln "usage: e8-dump [c|ptx]"
    return 1
  return 0
