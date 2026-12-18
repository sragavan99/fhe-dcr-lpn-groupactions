module

public import LevelledHE.Lib.SELevelled.EvalKey
public import LevelledHE.Lib.SELevelled.Reachable
import LevelledHE.Sanity.Levelled

@[expose] public section

namespace LevelledHE.Lib.SELevelled

open Cslib Cslib.Circuits Cslib.Probability
open LevelledHE.SE

variable {lam L : ℕ} {data : SE.LevelledKeyData}

theorem exponent_getD_lt (h : KeyDataFacts (SE.params lam) L data) (i : ℕ) :
    data.exponents.getD i 0 < 2 ^ (SE.params lam).ell := by
  by_cases hi : i < data.exponents.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.exponentBound _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    positivity

theorem ordinary_evalKey (h : KeyDataFacts (SE.params lam) L data) :
    SE.readEvalKey (SE.params lam) (data.words (SE.params lam)).evk = some data.ek := by
  let p := SE.params lam
  refine readEvalKey_evalKeyWord h.keyModulus h.base_lt ?_ ?_ ?_ ?_
  · rw [h.powerList, List.length_map, h.exponentLength, h.depth]
  · rw [h.powerList]
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    have hN := SESecurity.pos_of_isModulus h.modulus
    let : NeZero (data.ek.N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
    exact ZMod.val_lt _
  · rw [h.rowLength, h.depth]
  · intro row hrow
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hrow
    have hh := h.rowValid k (h.rowLength ▸ hk)
    rw [List.getD_eq_getElem _ _ hk] at hh
    exact ⟨hh.1, hh.2.1⟩

/-- The head exponent, rather than a separate field, generates the public power. -/
theorem ordinary_public_word (h : KeyDataFacts (SE.params lam) L data) :
    (data.words (SE.params lam)).pk = SE.publicKeyWord (SE.params lam).t
      ⟨data.ek.N, data.ek.g, SE.publicPower data.ek.N data.ek.g (data.exponents.getD 0 0)⟩ := by
  have he : 0 < data.exponents.length := by rw [h.exponentLength, SE.SchemeParams.M]; omega
  have hp : 0 < data.ek.powers.length := by rw [h.powerList, List.length_map]; exact he
  simp only [SE.LevelledKeyData.words]
  congr 2
  rw [List.headD_eq_getD, List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ he]
  have h' : 0 < (data.exponents.map (SE.publicPower data.ek.N data.ek.g)).length := by
    rw [List.length_map]
    exact he
  have hm := congrArg (fun xs : List ℕ => xs.getD 0 0) h.powerList
  rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ h', List.getElem_map] at hm
  exact hm

/-- The secret word holds the exponent at the last outer boundary. -/
theorem ordinary_secret_word (h : KeyDataFacts (SE.params lam) L data) :
    (data.words (SE.params lam)).sk =
      SE.secretKeyWord (SE.params lam).t (SE.params lam).ell data.ek.N
        (data.exponents.getD (L * ((SE.params lam).Gamma + 1)) 0) := by
  have he : data.exponents.length ≠ 0 := by rw [h.exponentLength, SE.SchemeParams.M]; omega
  have hp : data.exponents.length - 1 = L * ((SE.params lam).Gamma + 1) := by
    rw [h.exponentLength, SE.SchemeParams.M]
    omega
  simp only [SE.LevelledKeyData.words, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD, hp]

private theorem layerTable_eq_getD (h : KeyDataFacts (SE.params lam) L data)
    (i : ℕ) (hi : i < L) (j : ℕ) (hj : j ≤ (SE.params lam).Gamma) :
    (data.ek.layerTables (SE.params lam) i).getD j [] =
      data.ek.transitions.getD (i * ((SE.params lam).Gamma + 1) + j) [] := by
  let p := SE.params lam
  let k := i * (p.Gamma + 1)
  have hh : k + j < data.ek.transitions.length := by
    rw [h.rowLength]
    change k + j < (1 + L * (p.Gamma + 1)) - 1
    have hstep : (i + 1) * (p.Gamma + 1) ≤ L * (p.Gamma + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
    change j ≤ p.Gamma at hj
    dsimp only [k]
    rw [Nat.add_mul, Nat.one_mul] at hstep
    omega
  unfold SE.EvalKey.layerTables
  have hslot : j < ((data.ek.transitions.drop k).take (p.Gamma + 1)).length := by
    rw [List.length_take, List.length_drop]
    exact lt_min (Nat.lt_succ_of_le hj) (by omega)
  rw [List.getD_eq_getElem _ _ hslot, List.getD_eq_getElem _ _ hh,
    List.getElem_take, List.getElem_drop]

/-- The first and inner tables of a layer are positional slices of the supported key chain. -/
theorem layer_table_valid (h : KeyDataFacts (SE.params lam) L data) (i : ℕ) (hi : i < L)
    (j : ℕ) (hj : j ≤ (SE.params lam).Gamma) :
    let p := SE.params lam
    let base := i * (p.Gamma + 1)
    let row := (data.ek.layerTables p i).getD j []
    (SE.TransitionKey.mk ((SE.TransitionData.mk data.ek.N row).toPublic p.toTransitionParams)
      (data.exponents.getD (base + j) 0) (data.exponents.getD (base + (j + 1)) 0)).Valid := by
  dsimp only
  rw [layerTable_eq_getD h i hi j hj]
  rw [← Nat.add_assoc]
  refine (h.rowValid _ ?_).2.2
  let G := (SE.params lam).Gamma
  have hstep : (i + 1) * (G + 1) ≤ L * (G + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
  rw [Nat.add_mul, Nat.one_mul] at hstep
  change j ≤ G at hj
  change i * (G + 1) + j < 1 + L * (G + 1) - 1
  omega

end LevelledHE.Lib.SELevelled

end
