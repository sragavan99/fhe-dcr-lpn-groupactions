module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineTransitionRows
public import LevelledHE.Lib.Security.MonomialValue
public import LevelledHE.Lib.Security.PaillierStepBody

/-! The advised branch plan for generating one transition key in the Paillier simulator. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachineTransitionPlan.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Turing.MultiTapeTM
open LevelledHE.Lib.Security
open LevelledHE.Lib.SecureAlt (listMapM_congr)

/-- The variables of a monomial and its two branch decisions. -/
structure PaillierTransitionMonomialPlan where
  vars : List TransitionVariable
  selected : Bool
  kept : Bool
  deriving Inhabited

enc_structure encPaillierTransitionMonomialPlan : PaillierTransitionMonomialPlan where
  vars : (encList encTransitionVariable),
  selected : encBool,
  kept : encBool

/-- All row parameters and monomial descriptions in draw order. -/
structure PaillierTransitionPlan where
  rows : List PaillierTransitionRowPlan
  monomials : List PaillierTransitionMonomialPlan
  deriving Inhabited

enc_structure encPaillierTransitionPlan : PaillierTransitionPlan where
  rows : (encList encPaillierTransitionRowPlan),
  monomials : (encList encPaillierTransitionMonomialPlan)

/-- The transition parameters, exponent, source and destination moduli, and advice. -/
structure PaillierTransitionInput where
  t : ℕ
  e : ℕ
  N : ℕ
  N' : ℕ
  plan : PaillierTransitionPlan
  deriving Inhabited

enc_structure encPaillierTransitionInput : PaillierTransitionInput where
  t : encUnary,
  e : encNat,
  N : encNat,
  N' : encNat,
  plan : encPaillierTransitionPlan

/-- Emit the selected plaintext, encrypt a retained monomial, or draw a unit in its place. -/
noncomputable def drawPaillierTransitionMonomial (t N : ℕ) (rs : List ℕ) (f : List (List ℕ))
    (p : PaillierTransitionMonomialPlan) : DrawComp ℕ :=
  let m := monomialValueList rs f p.vars
  if p.selected then pure m else drawHybridEncrypt p.kept t N (m : ℤ)

/-- Draw all rows before evaluating the monomial plaintexts and drawing their ciphertexts. -/
noncomputable def drawPaillierTransition (p : PaillierTransitionInput) : DrawComp TransitionData := do
  let rows ← p.plan.rows.mapM (drawPaillierTransitionRow p.t p.e)
  let rs := p.plan.rows.map PaillierTransitionRowPlan.r
  let f := rows.map fun row => row.2.1
  let mons ← p.plan.monomials.mapM (drawPaillierTransitionMonomial p.t p.N' rs f)
  pure ⟨p.N, p.N', rows.map Prod.fst, rows.map fun row => row.2.2, mons⟩

/-- Describe the transition relative to the globally selected ciphertext slot. -/
noncomputable def paillierTransitionPlan (P : SchemeParams) (i h : ℕ) (s : PaillierSlot) :
    PaillierTransitionPlan where
  rows := (rList P.toTransitionParams).zipIdx.map (paillierTransitionRowPlan P i h s)
  monomials := (monomialSets P.toTransitionParams).zipIdx.map fun p =>
      ⟨p.1.toList.map Subtype.val, decide (PaillierSlot.monomial i h p.2 = s),
        decide ((PaillierSlot.monomial i h p.2).index P < s.index P)⟩

private theorem drawPaillierTransitionMonomials_eq (P : SchemeParams) (i h : ℕ) (s : PaillierSlot)
    (N' : ℕ) (f : List (List ℕ)) :
    (paillierTransitionPlan P i h s).monomials.mapM
      (drawPaillierTransitionMonomial P.t N' (rList P.toTransitionParams) f) =
      drawBodyMonomials P i h N' f (paillierCipherRule P s (fun _ m => pure m)) := by
  rw [paillierTransitionPlan, drawBodyMonomials, List.mapM_map]
  refine listMapM_congr _ fun p _ => ?_
  simp only [Function.comp_def, drawPaillierTransitionMonomial, paillierCipherRule, ordinaryCipherRule,
    decide_eq_true_eq, monomialValueList_eq_of_finset]

/-- The advised program agrees with the original ciphertext rule on the canonical plan. -/
theorem drawPaillierTransition_eq (P : SchemeParams) (i h : ℕ) (s : PaillierSlot) (N N' e : ℕ) :
    drawPaillierTransition ⟨P.t, e, N, N', paillierTransitionPlan P i h s⟩ =
      drawBodyTransition P i h (s.index P) N N' e.testBit (paillierCipherRule P s (fun _ m => pure m)) := by
  have hrows : (paillierTransitionPlan P i h s).rows.mapM (drawPaillierTransitionRow P.t e) =
      (rList P.toTransitionParams).zipIdx.mapM (fun r =>
        drawHybridMask P r.1 e.testBit (decide (maskSlot P i h r.2 < s.index P))) := by
    rw [paillierTransitionPlan, List.mapM_map]
    exact listMapM_congr _ fun r _ => drawPaillierTransitionRow_eq P i h s e r
  have hrs : (paillierTransitionPlan P i h s).rows.map PaillierTransitionRowPlan.r =
      rList P.toTransitionParams := by
    simp only [paillierTransitionPlan, List.map_map, Function.comp_def, paillierTransitionRowPlan,
      List.zipIdx_map_fst]
  simp only [drawPaillierTransition, drawBodyTransition, drawHybridMasked, bind_assoc, pure_bind, hrows, hrs]
  congr 1
  funext rows
  rw [drawPaillierTransitionMonomials_eq]

end LevelledHE.Lib.SecurityAlt

end
