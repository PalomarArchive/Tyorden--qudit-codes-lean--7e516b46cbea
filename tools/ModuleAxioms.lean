module

public import Lean

/-!
# The axioms of every theorem declared in a module

For each module named on the command line, this script loads the compiled module and, for every
theorem declared in that module itself (internal auxiliary names are left out), prints the axioms
that its statement and proof depend on, as computed by Lean's own `Lean.collectAxioms` (the
function behind `#print axioms`). It reports `PASS` if no theorem depends on an
axiom other than `propext`, `Quot.sound` and `Classical.choice`. It is a companion to the
`#print axioms` lines inside the proof files, which name only the main theorems.

Run from the repository root, after `lake build`:

    lake env lean --run tools/ModuleAxioms.lean <module> ...
-/

open Lean

def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

public unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: lake env lean --run tools/ModuleAxioms.lean <module> ..."
    return 2
  initSearchPath (← findSysroot)
  let mut ok := true
  for a in args do
    let mod := a.toName
    let env ← importModules #[{ module := mod }] {} (trustLevel := 1024)
    let some idx := env.header.moduleNames.idxOf? mod | throw <| IO.userError s!"no module {mod}"
    let mut thms : Array Name := #[]
    for n in env.header.moduleData[idx]!.constNames do
      if let some (.thmInfo _) := env.find? n then
        if !n.isInternal then
          thms := thms.push n
    thms := thms.qsort (·.toString < ·.toString)
    IO.println s!"== module {mod}: {thms.size} theorems declared in it"
    let mut bad := 0
    for t in thms do
      let (axs, _) ← ((Lean.collectAxioms t : CoreM (Array Name)).toIO
        { fileName := "<ModuleAxioms>", fileMap := default } { env := env })
      let axs := axs.qsort (·.toString < ·.toString)
      let extra := axs.filter (fun x => !permitted.contains x)
      if !extra.isEmpty then
        bad := bad + 1
        ok := false
      IO.println s!"{t}: {axs}{if extra.isEmpty then "" else s!"   NOT PERMITTED: {extra}"}"
    IO.println s!"== module {mod}: {thms.size - bad} of {thms.size} theorems use only propext, Quot.sound, Classical.choice (or fewer)"
  IO.println (if ok then "RESULT: PASS" else "RESULT: FAIL")
  return if ok then 0 else 1
