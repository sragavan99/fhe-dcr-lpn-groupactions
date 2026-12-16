module

public import LevelledHE.Lib.GLevelled.KeySupport
public import LevelledHE.Lib.GLevelled.WordLength
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import LevelledHE.Proofs.lem_g_params
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
public import CslibFrontier.Foundations.Data.Nat.BinarySize

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Encoding

private theorem params_J_polynomiallyBounded : PolynomiallyBounded (fun lam : ℕ => (G.params lam).J) := by
  have h : PolynomiallyBounded (fun lam : ℕ => 2 * (lam + 2)) := by fun_prop
  apply h.mono
  filter_upwards [LevelledHE.lem_g_params.2.2.2.2.2.1] with lam hLam
  exact hLam.1.trans (Lib.Params.pow_clog_le_two_mul (by omega))

theorem levelledKeyLaw_widths (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ lam L keys, keys ∈ ((levelledScheme F).keyLaw lam L).support →
      keys.publicKey.length ≤ P.eval lam ∧ keys.evalKey.length ≤ (L + 1) * P.eval lam ∧
        keys.secretKey.length = (G.params lam).b := by
  let pp := fun lam => F.descriptionBits (G.params lam).b
  let width := fun lam => F.pointBits (G.params lam).b
  let J := fun lam => (G.params lam).J
  let size := fun lam => 2 * pp lam + 3 + 2 * width lam * (J lam + 1)
  have hb := Lib.GSetup.params_b_polynomiallyBounded
  have hpp : PolynomiallyBounded pp := (Lib.GSetup.descriptionBits_polynomiallyBounded F).comp hb
  have hw : PolynomiallyBounded width := F.pointSize.comp hb
  have hJ : PolynomiallyBounded J := params_J_polynomiallyBounded
  have hs : PolynomiallyBounded size := by dsimp only [size]; fun_prop
  obtain ⟨P, hP⟩ := hs.exists_polynomial_le
  refine ⟨P, fun lam L keys hkeys => ⟨?_, ?_, levelledKeyLaw_secret_width F (G.params lam) L keys hkeys⟩⟩
  · rcases levelledKeyLaw_cases F (G.params lam) L keys hkeys with rfl | ⟨D, data, secret, hD, hl, _, rfl⟩
    · exact Nat.zero_le _
    · have hdesc : D.pp.length = pp lam :=
        F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩)
      have hpoint : D.pointBits = width lam := F.pointWidth _ _ _ hD
      simp only [levelledKeyWords, levelledPublicKeyWord, id_eq, List.length_append, length_delimit,
        (hl 0).1, (hl 0).2, hdesc, hpoint]
      apply (Nat.le_trans ?_ (hP lam).2)
      have h : 2 * width lam ≤ 2 * width lam * (J lam + 1) :=
        Nat.le_mul_of_pos_right _ (by omega)
      dsimp only [size]
      omega
  · rcases levelledKeyLaw_cases F (G.params lam) L keys hkeys with rfl | ⟨D, data, secret, hD, hl, hp, rfl⟩
    · exact Nat.zero_le _
    · have hdesc : D.pp.length = pp lam :=
        F.descriptionWidth _ _ ((F.descriptionSupport _ _).mpr ⟨D, hD⟩)
      have hpoint : D.pointBits = width lam := F.pointWidth _ _ _ hD
      have hl' : ((List.finRange (L + 1)).flatMap (fun i =>
          (data.levels i).1 ++ (data.levels i).2)).length = (L + 1) * (2 * width lam) := by
        rw [flatMap_fixed_width _ _ (2 * width lam) (fun i _ => by
          simp only [List.length_append, (hl i).1, (hl i).2, hpoint, two_mul]), List.length_finRange]
      have hp' (i : Fin L) : ((List.finRange (G.params lam).dictionaryList.length).flatMap (fun j =>
          (data.pairs i j).1 ++ (data.pairs i j).2)).length = J lam * (2 * width lam) := by
        rw [flatMap_fixed_width _ _ (2 * width lam) (fun j _ => by
          simp only [List.length_append, (hp i j).1, (hp i j).2, hpoint, two_mul]),
          List.length_finRange, Lib.GRead.dictionaryList_length]
      have hp'' : ((List.finRange L).flatMap (fun i =>
          (List.finRange (G.params lam).dictionaryList.length).flatMap (fun j =>
            (data.pairs i j).1 ++ (data.pairs i j).2))).length = L * (J lam * (2 * width lam)) := by
        rw [flatMap_fixed_width _ _ (J lam * (2 * width lam)) (fun i _ => hp' i), List.length_finRange]
      simp only [levelledKeyWords, levelledEvalKeyWord, id_eq, List.length_append, length_delimit, hl', hp'', hdesc]
      apply (Nat.le_trans ?_ (Nat.mul_le_mul_left (L + 1) (hP lam).2))
      have hb : (encNat L).length ≤ L := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le_self L
      have hpFrame : 2 * pp lam + 1 ≤ (L + 1) * (2 * pp lam + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      have hJFrame : L * (J lam * (2 * width lam)) ≤ (L + 1) * (J lam * (2 * width lam)) :=
        Nat.mul_le_mul_right _ (by omega)
      have hSize : (L + 1) * size lam = (L + 1) * (2 * pp lam + 1) +
          2 * (L + 1) + (L + 1) * (2 * width lam) + (L + 1) * (J lam * (2 * width lam)) := by
        dsimp only [size]
        ring
      rw [hSize]
      omega

end LevelledHE.Lib.GLevelled
end
