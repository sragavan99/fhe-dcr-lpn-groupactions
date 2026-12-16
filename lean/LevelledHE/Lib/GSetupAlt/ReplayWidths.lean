module

public import LevelledHE.Lib.GSecurity.View
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.GSetup.DescriptionBounds
public import LevelledHE.Proofs.lem_g_params
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Cslib.Encoding Filter G
open Turing.MultiTapeTM
open GSecurity (levelledViewWidth)

theorem dictionaryIndexWords_length_le {b : ℕ} (dict : List (Finset (Fin b))) :
    ((encList (encList encNat)) (dict.map fun I => I.sort.map Fin.val)).length ≤
      dict.length * (2 * (b * (2 * b + 1)) + 1) := by
  have hdict := length_encList_le (encList encNat) (dict.map fun I => I.sort.map Fin.val)
    (b := b * (2 * b + 1)) ?_
  · simpa only [List.length_map] using hdict
  · intro row hrow
    obtain ⟨I, _, rfl⟩ := List.mem_map.mp hrow
    have hi := length_encList_le encNat (I.sort.map Fin.val) (b := b) ?_
    · rw [List.length_map, Finset.length_sort] at hi
      exact hi.trans (Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ I))
    · intro i hi
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact (length_encNat_le_self j.val).trans j.isLt.le

theorem levelledViewWidth_polynomiallyBounded {L J D W : ℕ → ℕ}
    (hL : PolynomiallyBounded L) (hJ : PolynomiallyBounded J)
    (hD : PolynomiallyBounded D) (hW : PolynomiallyBounded W) :
    PolynomiallyBounded (fun n => levelledViewWidth (L n) (J n) (D n) (W n)) := by
  have hDepthBits : PolynomiallyBounded (fun n => (encNat (L n)).length) :=
    hL.mono_of_le fun n => length_encNat_le_self (L n)
  dsimp only [levelledViewWidth]
  fun_prop

theorem paramsDictionaryLength_polynomiallyBounded :
    PolynomiallyBounded (fun lam => (G.params lam).dictionaryList.length) := by
  have h := GSecurity.dictionarySize_polynomiallyBounded LevelledHE.lem_g_params
  exact h.mono_of_le fun lam => (LevelledHE.lem_g_params.1 lam).2.2.2.2.le

theorem paramsPointWidth_polynomiallyBounded (F : ActionFamily) :
    PolynomiallyBounded (fun lam => F.pointBits (G.params lam).b) :=
  F.pointSize.comp GSetup.params_b_polynomiallyBounded

theorem paramsDescriptionWidth_polynomiallyBounded (F : ActionFamily) :
    PolynomiallyBounded (fun lam => F.descriptionBits (G.params lam).b) :=
  (GSetup.descriptionBits_polynomiallyBounded F).comp GSetup.params_b_polynomiallyBounded

theorem framedLevelledViewWidth_polynomiallyBounded (F : ActionFamily) {depths : ℕ → ℕ}
    (hdepths : PolynomiallyBounded depths) :
    PolynomiallyBounded (fun lam => 2 *
      levelledViewWidth (depths lam) (G.params lam).dictionaryList.length
        (F.descriptionBits (G.params lam).b) (F.pointBits (G.params lam).b) + 1) := by
  have h := levelledViewWidth_polynomiallyBounded hdepths paramsDictionaryLength_polynomiallyBounded
    (paramsDescriptionWidth_polynomiallyBounded F) (paramsPointWidth_polynomiallyBounded F)
  fun_prop

end LevelledHE.Lib.GSetupAlt
end
