import LevelledHE

/-!
# Audit of labels and axioms

Run as `lake env lean scripts/Audit.lean`; `scripts/audit.py` reads the output. For every label
(a `def L : Prop` in `LevelledHE.Statements`) it prints one line

    LABEL <L> <status> axioms=<a,b,…> uses=<L',…>

* `status` is `proved` (only standard axioms), `open` (depends on `sorryAx`), `missing` (no
  `LevelledHE.L`), `mismatch` (`LevelledHE.L` is not a theorem of type exactly `LevelledHE.Statements.L`), or
  `bad` (depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`, `sorryAx`).
* `uses` lists the other labels whose proofs `LevelledHE.L` refers to, directly or through helper
  lemmas in `LevelledHE`.

It also prints `CONST <name> <problem>` for every other constant of the project that declares an
axiom, depends on a non-standard axiom, or contains `sorry` itself (sorry is allowed only in the
modules `LevelledHE.Proofs.*`: the proof of a label and the named gap lemmas of an unfinished proof),
and `END` at the end.
-/

open Lean Meta Elab Command

namespace LevelledHEAudit

def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The project's own constants: under `LevelledHE`, not internal. -/
def isOurs (n : Name) : Bool :=
  (`LevelledHE).isPrefixOf n && !n.isInternalDetail

def labelOf? (env : Environment) (n : Name) : Option Name :=
  match n with
  | .str (.str (.str .anonymous "LevelledHE") "Statements") s =>
    match env.find? n with
    | some (.defnInfo d) => if d.type == .sort .zero then some (.str .anonymous s) else none
    | _ => none
  | _ => none

/-- The constants of the project reachable from `n` (including `n`). -/
partial def reach (env : Environment) (n : Name) (seen : NameSet := {}) : NameSet := Id.run do
  if seen.contains n then return seen
  let mut seen := seen.insert n
  match env.find? n with
  | none => return seen
  | some ci =>
    for m in ci.getUsedConstantsAsSet do
      if isOurs m then
        seen := reach env m seen
    return seen

def directSorry (ci : ConstantInfo) : Bool :=
  ci.getUsedConstantsAsSet.contains ``sorryAx

/-- Whether `n` is declared in a module `LevelledHE.Proofs.*`. Named gap lemmas of an unfinished proof
live there, above the label's theorem, and may contain `sorry`; the label is then `open`. -/
def inProofsModule (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => (`LevelledHE.Proofs).isPrefixOf (env.header.moduleNames[idx.toNat]!)
  | none => false

def showNames (ns : List Name) : String :=
  ",".intercalate (ns.map toString)

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut labels : Array Name := #[]
  for (n, _) in env.constants.toList do
    if let some l := labelOf? env n then labels := labels.push l
  labels := labels.qsort (·.toString < ·.toString)
  let proofOf (l : Name) : Name := `LevelledHE ++ l
  for l in labels do
    let p := proofOf l
    match env.find? p with
    | none => logInfo m!"LABEL {l} missing axioms= uses="
    | some ci =>
      let okType := ci.type == mkConst (`LevelledHE.Statements ++ l)
      let isThm := ci matches .thmInfo _
      let axs ← liftCoreM <| collectAxioms p
      let axs := axs.toList
      let used := (reach env p).toList.filterMap fun m =>
        if m != p && labels.any (proofOf · == m) then some (m.replacePrefix `LevelledHE .anonymous)
        else none
      let status :=
        if !(okType && isThm) then "mismatch"
        else if axs.any (fun a => !(standard.contains a) && a != ``sorryAx) then "bad"
        else if axs.contains ``sorryAx then "open"
        else "proved"
      logInfo m!"LABEL {l} {status} axioms={showNames axs} uses={showNames used}"
  -- every other constant of the project
  for (n, ci) in env.constants.toList do
    if !isOurs n then continue
    if labels.any (proofOf · == n) then continue
    if ci matches .axiomInfo _ then
      logInfo m!"CONST {n} declares-axiom"
      continue
    if directSorry ci && !inProofsModule env n then
      logInfo m!"CONST {n} contains-sorry"
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.toList.filter fun a => !(standard.contains a) && a != ``sorryAx
    if !bad.isEmpty then
      logInfo m!"CONST {n} bad-axioms={showNames bad}"
  logInfo "END"

end LevelledHEAudit
