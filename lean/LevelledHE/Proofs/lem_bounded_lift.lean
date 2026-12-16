module

public import LevelledHE.Statements.lem_bounded_lift
public import LevelledHE.Lib.Transition.BoundedLiftArithmetic
public import LevelledHE.Lib.Transition.BoundedLiftPolynomial
public import LevelledHE.Proofs.lem_checksum
public import LevelledHE.Proofs.lem_crt_identity
public import LevelledHE.Proofs.lem_paillier
public import LevelledHE.Proofs.lem_residue_poly

/-! The checksum selectors and the scaled CRT identity give the bounded lift. -/

@[expose] public section

namespace LevelledHE

theorem lem_bounded_lift : Statements.lem_bounded_lift := by
  intro π hπ key hkey c hc coins
  refine ⟨Lib.Transition.decPoly_fieldDegree_le lem_residue_poly hπ hkey, ?_⟩
  intro hgood
  apply Lib.Transition.bounded_lift_of_table_eval lem_checksum lem_crt_identity lem_paillier hπ hkey hc
  intro P
  exact Lib.Transition.boolEval_betaP_of_interval lem_residue_poly hπ hkey P
    (lem_checksum π hπ key.pub.N hkey.modulus c hc P P.property (exponentBits π key.pub.N)).1
    (hgood P)

end LevelledHE

end
