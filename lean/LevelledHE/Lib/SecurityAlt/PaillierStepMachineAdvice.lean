module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineBase
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineTransitionPlan
public import LevelledHE.Lib.Security.PaillierStepTestRead

/-! The static input of the capped Paillier simulator. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineAdvice.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Turing.MultiTapeTM LevelledHE.Lib.Security

abbrev PaillierMachinePlans := List (List PaillierTransitionPlan)
abbrev encPaillierMachinePlans : PaillierMachinePlans ↪ List Bool :=
  encList (encList encPaillierTransitionPlan)

abbrev PaillierMachineAdvice := PaillierMachineShape × PaillierMachinePlans × PaillierSlot
abbrev encPaillierMachineAdvice : PaillierMachineAdvice ↪ List Bool :=
  encProd encPaillierMachineShape (encProd encPaillierMachinePlans encPaillierSlot)

/-- With the parameters and selected slot fixed, prepare all the bounded draw traversals. -/
noncomputable def paillierMachineAdvice (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) :
    PaillierMachineAdvice :=
  (paillierMachineShape P v L b s,
    (List.range L).map (fun i => (List.range P.Gamma).map fun h => paillierTransitionPlan P i h s), s)

end LevelledHE.Lib.SecurityAlt

end
