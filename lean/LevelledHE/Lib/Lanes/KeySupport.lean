module

public import LevelledHE.Lib.Lanes.LaneBounds
public import LevelledHE.Lib.Secure.DrawCount
public import LevelledHE.Sanity.Chain
import CslibFrontier.Foundations.Data.List.GetD
import LevelledHE.Sanity.Samplers

/-! The moduli and supported draws of a key used for layer evaluation. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib

private theorem support_mapM_range {α : Type} (possible : SamplerRequest → Set (Option ℕ))
    {n : ℕ} {f : ℕ → DrawComp α} {xs : List α}
    (hs : xs ∈ OracleComp.supportWith possible ((List.range n).mapM f)) :
    xs.length = n ∧ ∀ i < n, ∀ d, xs.getD i d ∈ OracleComp.supportWith possible (f i) := by
  have hr := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hs
  have hlen : xs.length = n := hr.length_eq.symm.trans List.length_range
  refine ⟨hlen, fun i hi d => ?_⟩
  have hi' : i < xs.length := hlen ▸ hi
  rw [List.getD_eq_getElem _ _ hi']
  simpa only [List.getElem_range] using
    Sanity.Chain.forall₂_getElem hr i (List.length_range.symm ▸ hi) hi'

private theorem support_mapM_range_range {α : Type} (possible : SamplerRequest → Set (Option ℕ))
    {n m : ℕ} {f : ℕ → ℕ → DrawComp α} {xs : List (List α)}
    (hs : xs ∈ OracleComp.supportWith possible ((List.range n).mapM fun i => (List.range m).mapM (f i))) :
    xs.length = n ∧ ∀ i < n,
      (xs.getD i []).length = m ∧ ∀ j < m, ∀ d,
        (xs.getD i []).getD j d ∈ OracleComp.supportWith possible (f i j) := by
  obtain ⟨hlen, hrow⟩ := support_mapM_range possible hs
  exact ⟨hlen, fun i hi => support_mapM_range possible (hrow i hi [])⟩

private theorem getD_map_range {α : Type} (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  have h : i < ((List.range n).map f).length := by simpa only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ h, List.getElem_map, List.getElem_range]

/-- The modulus at a stage of the transition chain of a layer. -/
noncomputable def layerModulus (S : LevelledSetup) (lam : ℕ) (ek : EvalKey) (k h : ℕ) : ℕ :=
  if h < (S.prm lam).Gamma then (ek.inner.getD k []).getD h 0 else ek.boundary.getD (k + 1) 0

/-- The public data for the transition at the given level of the layer. -/
def layerTransition (ek : EvalKey) (k h : ℕ) : TransitionData :=
  (ek.transitions.getD k []).getD h default

/-- A supported draw of a transition uses the requested source and destination moduli. -/
theorem endpoints_of_mem_drawTransition {P : SchemeParams} {N N' : ℕ}
    {d : TransitionData} {f : List (List ℕ)}
    (hs : (d, f) ∈ (ProbComp.eval (DrawComp.run (drawTransition P N N'))).support) :
    d.N = N ∧ d.N' = N' := by
  rw [Sanity.Samplers.support_run] at hs
  simp only [drawTransition, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff, Prod.mk.injEq] at hs
  obtain ⟨m, _, mons, _, rfl, _⟩ := hs
  exact ⟨rfl, rfl⟩

/-- Supported ordinary keys come from valid boundary and inner moduli and from their prescribed
programs for the encrypted key bits and transition data. -/
structure KeyDrawSupport (S : LevelledSetup) (lam L : ℕ) (keys : Keys) (ek : EvalKey) : Prop where
  boundary_length : ek.boundary.length = L + 1
  public_key : keys.pk = .modulus (ek.boundary.getD 0 0)
  secret_key : ∃ p q, keys.sk = .factors p q ∧ ek.boundary.getD L 0 = p * q
  boundary_modulus : ∀ k ≤ L, IsModulus (S.prm lam).t (ek.boundary.getD k 0)
  chain_modulus : ∀ k < L, ∀ h, IsModulus (S.prm lam).t (layerModulus S lam ek k h)
  key_bits : ∀ k < L, ek.keyBits.getD k [] ∈ (ProbComp.eval (DrawComp.run
    (drawKeyBits (S.prm lam).t (layerModulus S lam ek k 0)
      (fun i => (decExpOne (ek.boundary.getD k 0)).testBit i)))).support
  transition_length : ∀ k < L, (ek.transitions.getD k []).length = (S.prm lam).Gamma
  transition : ∀ k < L, ∀ h < (S.prm lam).Gamma, ∃ f,
    (layerTransition ek k h, f) ∈ (ProbComp.eval (DrawComp.run
      (drawTransition (S.prm lam) (layerModulus S lam ek k h)
        (layerModulus S lam ek k (h + 1))))).support

/-- Extract each of the supported draws from the data of a real generated key. -/
theorem keyDrawSupport_of_mem_keyGen (S : LevelledSetup) (lam L : ℕ) (ht : S.Tests lam)
    (keys : Keys) (ek : EvalKey) (hevk : keys.evk = .key ek)
    (hk : keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support) :
    KeyDrawSupport S lam L keys ek := by
  classical
  rw [Sanity.Samplers.support_run] at hk
  simp only [LevelledSetup.keyGen, ite_eq_left ht, OracleComp.mem_supportWith_bind_iff] at hk
  obtain ⟨bnd, hbnd, inn, hinn, hk⟩ := hk
  split at hk
  · next bnd' inn' hb hi =>
    let P := S.prm lam
    let t := P.t
    let Γ := P.Gamma
    let M := fun k => modOf (bnd'.getD k (0, 0))
    let N := fun k h => if h < Γ then modOf ((inn'.getD k []).getD h (0, 0)) else M (k + 1)
    have ht' : 1 ≤ t := (by decide : 1 ≤ 64).trans ht.t_ge
    have hM := Lib.Secure.isModulus_of_mem_modulusRow ht' hbnd hb
    have hN := Lib.Secure.isModulus_of_mem_modulusRows ht' hinn hi
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hk
    obtain ⟨bits, hbits, trans, htrans, rfl⟩ := hk
    simp only [EvaluationKey.key.injEq] at hevk
    subst ek
    let E : EvalKey := ⟨(List.range (L + 1)).map M, (List.range L).map fun k => (List.range Γ).map (N k),
      bits, trans.map fun l => l.map Prod.fst⟩
    change KeyDrawSupport S lam L _ E
    have hbnd_eq (k : ℕ) (hk : k ≤ L) : E.boundary.getD k 0 = M k :=
      getD_map_range M (Nat.lt_succ_of_le hk) 0
    have hchain (k : ℕ) (hk : k < L) (h : ℕ) : layerModulus S lam E k h = N k h := by
      unfold layerModulus
      change (if h < Γ then (E.inner.getD k []).getD h 0 else E.boundary.getD (k + 1) 0) = _
      by_cases hh : h < Γ
      · rw [ite_eq_left hh]
        change (((List.range L).map fun k => (List.range Γ).map (N k)).getD k []).getD h 0 = _
        rw [getD_map_range _ hk, getD_map_range _ hh]
      · rw [ite_eq_right hh, hbnd_eq _ (Nat.succ_le_of_lt hk)]
        exact (ite_eq_right hh).symm
    obtain ⟨hrowsLen, hrowsSupp⟩ := support_mapM_range_range (n := L) (m := Γ) (xs := trans)
      (f := fun i j => drawTransition P (N i j) (N i (j + 1))) _ htrans
    have hrowMap (k : ℕ) (hk : k < L) :
        E.transitions.getD k [] = (trans.getD k []).map Prod.fst :=
      List.getD_map_of_lt (fun l : List (TransitionData × List (List ℕ)) => l.map Prod.fst)
        trans [] [] (hrowsLen.symm ▸ hk)
    refine ⟨by simp only [E, List.length_map, List.length_range], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hbnd_eq 0 (Nat.zero_le L)]
    · exact ⟨_, _, rfl, hbnd_eq L le_rfl⟩
    · intro k hk
      rw [hbnd_eq k hk]
      exact hM.2 k (Nat.lt_succ_of_le hk)
    · intro k hk h
      rw [hchain k hk h]
      change IsModulus t (if h < Γ then _ else _)
      split
      · next hh => exact hN k hk h hh
      · exact hM.2 (k + 1) (by omega)
    · intro k hk
      rw [hbnd_eq k hk.le, hchain k hk, Sanity.Samplers.support_run]
      exact (support_mapM_range _ hbits).2 k hk []
    · intro k hk
      rw [hrowMap k hk, List.length_map]
      exact (hrowsSupp k hk).1
    · intro k hk h hh
      rw [hchain k hk, hchain k hk]
      let row := trans.getD k []
      obtain ⟨hrowLen, hrowSupp⟩ := hrowsSupp k hk
      let tr := row.getD h default
      refine ⟨tr.2, ?_⟩
      have he : layerTransition E k h = tr.1 := by
        rw [layerTransition, hrowMap k hk]
        have hhi : h < row.length := hrowLen.symm ▸ hh
        exact List.getD_map_of_lt Prod.fst row default default hhi
      rw [he, Sanity.Samplers.support_run]
      exact hrowSupp h hh default
  · have he : keys = Keys.dummy := hk
    subst keys
    cases hevk

end LevelledHE.Lib.Lanes

end
