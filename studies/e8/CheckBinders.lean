import Lean.Meta.InferType
import Lean.Meta.Transform
import HoloEmit.E8

/-!
Standalone audit. Read one fully qualified theorem name per line from the file named by E8_THEOREMS.
Test occurrences in the elaborated proof after instantiating its telescope and
reducing beta redexes and local definitions, including unused let bindings.
-/

open Lean Meta

set_option maxHeartbeats 2000000 in
run_meta do
  let env ← getEnv
  let some path ← IO.getEnv "E8_THEOREMS" | throwError "Missing E8_THEOREMS path"
  let input ← IO.FS.readFile path
  let mut seen : Array Name := #[]
  let mut props : Nat := 0
  for line in input.splitOn "\n" do
    let name := line.trimAscii.toString.toName
    if name.isAnonymous then continue
    if seen.contains name then throwError "Duplicate theorem {name}"
    let some (.thmInfo th) := env.find? name | throwError "No theorem named {name}"
    let count ← forallTelescope th.type fun args _ => do
      let proof := th.value.betaRev args.reverse (useZeta := true)
      let body ← Core.betaReduce (← zetaReduce proof)
      let mut n : Nat := 0
      for arg in args do
        if ← isProp (← inferType arg) then
          unless body.containsFVar arg.fvarId! do
            throwError "Unused Prop binder {arg} of {name}"
          n := n + 1
      return n
    props := props + count
    seen := seen.push name
  if seen.isEmpty then throwError "Empty theorem list"
  logInfo m!"{seen.size} theorems, {props} Prop binders, 0 unused"
