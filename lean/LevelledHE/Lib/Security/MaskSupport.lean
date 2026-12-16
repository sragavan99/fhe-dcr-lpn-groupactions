module

public import LevelledHE.Lib.Security.MaskChain
public import LevelledHE.Statements.lem_admissible
public import LevelledHE.Lib.Security.Capped
import LevelledHE.Lib.Efficiency.MonomialStructure
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Sanity.Chain
import LevelledHE.Sanity.Params
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import LevelledHE.Lib.Security.PaillierStepPrimes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.EncLen

/-! Dimensions and encoded length of the supported auxiliary samples for a mask step. -/

/-! Adapted from the first version’s `Lib/Secure/MaskSupport.lean`. -/

@[expose] public section

open LevelledHE.Lib.Secure

namespace LevelledHE.Lib.Security

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM SecureAlt

private theorem exactEval_mapM_shape {α β : Type} {xs : List α} {ys : List β}
    {f : α → DrawComp β} (h : ys ∈ (DrawComp.exactEval (xs.mapM f)).support) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, y ∈ (DrawComp.exactEval (f x)).support := by
  unfold DrawComp.exactEval exactRun at h ⊢
  rw [OracleComp.support_evalWith] at h
  have hF := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ h
  refine ⟨hF.length_eq.symm, ?_⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  have hi' : i < xs.length := hF.length_eq.symm ▸ hi
  refine ⟨xs[i], List.getElem_mem hi', ?_⟩
  rw [OracleComp.support_evalWith]
  exact Sanity.Chain.forall₂_getElem hF i hi' hi

private theorem forall_of_getD {α : Type} (xs : List α) (i : ℕ) (a : α)
    {P : α → Prop} (hi : i < xs.length) (h : ∀ x ∈ xs, P x) : P (xs.getD i a) := by
  rw [List.getD_eq_getElem _ _ hi]
  exact h _ (List.getElem_mem hi)

private theorem option_mapM_shape {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ y ∈ ys, ∃ x ∈ xs, f x = some y := by
  have hF := List.mapM_eq_some_iff_forall₂.mp h
  refine ⟨hF.length_eq.symm, ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hi' : i < xs.length := hF.length_eq.symm ▸ hi
  exact ⟨xs[i], List.getElem_mem hi', Sanity.Chain.forall₂_getElem hF i hi' hi⟩

private theorem exactEval_drawModulus_row (hSamplers : Statements.lem_samplers)
    {t v k : ℕ} (ht : 64 ≤ t) {raw : List (Option (ℕ × ℕ))} {row : List (ℕ × ℕ)}
    (hraw : raw ∈ (DrawComp.exactEval ((List.range k).mapM fun _ => drawModulus t v)).support)
    (hrow : raw.mapM id = some row) :
    row.length = k ∧ ∀ pq ∈ row, IsModulus t (modOf pq) := by
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hraw
  obtain ⟨hlen', hmem'⟩ := option_mapM_shape hrow
  refine ⟨by simpa only [hlen, List.length_range] using hlen', ?_⟩
  intro pq hpq
  obtain ⟨q, hq, he⟩ := hmem' pq hpq
  obtain ⟨_, _, hd⟩ := hmem q hq
  change q = some pq at he
  exact isModulus_of_exact_drawModulus hSamplers ht (he ▸ hd)

private theorem exactEval_drawModulus_rows (hSamplers : Statements.lem_samplers)
    {t v L Γ : ℕ} (ht : 64 ≤ t) {raw : List (List (Option (ℕ × ℕ)))} {rows : List (List (ℕ × ℕ))}
    (hraw : raw ∈ (DrawComp.exactEval ((List.range L).mapM fun _ =>
      (List.range Γ).mapM fun _ => drawModulus t v)).support)
    (hrows : raw.mapM (·.mapM id) = some rows) :
    rows.length = L ∧ ∀ row ∈ rows, row.length = Γ ∧ ∀ pq ∈ row, IsModulus t (modOf pq) := by
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hraw
  obtain ⟨hlen', hmem'⟩ := option_mapM_shape hrows
  refine ⟨by simpa only [hlen, List.length_range] using hlen', ?_⟩
  intro row hr
  obtain ⟨q, hq, he⟩ := hmem' row hr
  obtain ⟨_, _, hd⟩ := hmem q hq
  exact exactEval_drawModulus_row hSamplers ht hd he

private theorem modulus_sq_lt {t N : ℕ} (hN : IsModulus t N) :
    N ^ 2 < 2 ^ (4 * t) := by
  obtain ⟨p, q, _, _, _, _, hp, _, hq, rfl⟩ := hN
  calc
    (p * q) ^ 2 < (2 ^ t * 2 ^ t : ℕ) ^ 2 := by gcongr
    _ = 2 ^ (4 * t) := by rw [← pow_add, ← pow_mul]; congr 1; omega

private theorem isModulus_pos {t N : ℕ} (hN : IsModulus t N) : 0 < N := by
  obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
  exact Nat.mul_pos hp.pos hq.pos

private theorem exactEval_drawHybridEncrypt_lt (hSamplers : Statements.lem_samplers)
    {t N c : ℕ} (hN : IsModulus t N) (kept : Bool) (μ : ℤ)
    (hc : c ∈ (DrawComp.exactEval (drawHybridEncrypt kept t N μ)).support) :
    c < 2 ^ (4 * t) := by
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ (Nat.ne_of_gt (isModulus_pos hN))⟩
  have hlt (y : ZMod (N ^ 2)) : y.val < 2 ^ (4 * t) := (ZMod.val_lt y).trans (modulus_sq_lt hN)
  cases kept
  · rw [show drawHybridEncrypt false t N μ = drawUnit t N from rfl,
      exactEval_drawUnit_eq_uniform hSamplers t N hN, PMF.mem_support_map_iff] at hc
    obtain ⟨u, _, rfl⟩ := hc
    exact hlt _
  · rw [show drawHybridEncrypt true t N μ = drawEncrypt t N μ from rfl,
      exactEval_drawEncrypt_eq_uniform hSamplers t N hN μ, PMF.mem_support_map_iff] at hc
    obtain ⟨u, _, rfl⟩ := hc
    exact hlt _

private theorem mod_lt {t N : ℕ} (hN : IsModulus t N) : N < 2 ^ (4 * t) := by
  have hsq := modulus_sq_lt hN
  have hpos := isModulus_pos hN
  have hle : N ≤ N ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hpos
  exact hle.trans_lt hsq

private def ListBound {α : Type} (K : ℕ) (P : α → Prop) (xs : List α) : Prop :=
  xs.length ≤ K ∧ ∀ x ∈ xs, P x

private theorem ListBound.map {α β : Type} {K : ℕ} {P : α → Prop} {Q : β → Prop}
    {xs : List α} (h : ListBound K P xs) (f : α → β) (hf : ∀ a, P a → Q (f a)) :
    ListBound K Q (xs.map f) := by
  refine ⟨by simpa only [List.length_map] using h.1, ?_⟩
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  exact hf a (h.2 a ha)

private def NatWordBound (K : ℕ) (a : ℕ) : Prop :=
  (encNat a).length ≤ K

private theorem natWordBound_of_lt {a t K : ℕ} (h : a < 2 ^ (4 * t)) (ht : 4 * t ≤ K) :
    NatWordBound K a :=
  (length_encNat_eq_size a).trans_le ((Nat.size_le.mpr h).trans ht)

private theorem rowBound_of_field {r k d t K : ℕ} [NeZero r]
    (hr : r < 2 ^ t) (hk : k ≤ K) (hd : d ≤ K) (ht : 4 * t ≤ K)
    (z : Matrix (Fin k) (Fin d) (ZMod r) × (Fin k → ZMod r)) :
    ListBound K (ListBound K (NatWordBound K)) (maskOutputOfField r k d z).1 ∧
      ListBound K (NatWordBound K) (maskOutputOfField r k d z).2 := by
  have hl (y : ZMod r) : NatWordBound K y.val := by
    apply natWordBound_of_lt (t := t) _ ht
    exact ((ZMod.val_lt y).trans hr).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  refine ⟨⟨by simpa only [maskOutputOfField, List.length_ofFn] using hk, ?_⟩,
    ⟨by simpa only [maskOutputOfField, List.length_ofFn] using hk, ?_⟩⟩
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact ⟨by simpa only [List.length_ofFn] using hd, fun a ha => by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hl _⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    exact hl _

private theorem exactEval_drawHybridMask_bound (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n : ℕ) (hTests : S.Tests n) {r K : ℕ}
    (hr : r ∈ rList (S.tp n)) (ht : 4 * (S.prm n).t ≤ K) (hd : (S.prm n).d r ≤ K)
    (x : ℕ → Bool) (kept : Bool) {z : MaskOutput}
    (hz : z ∈ (DrawComp.exactEval ((fun m => (m.1, m.2.2) : _ → MaskOutput) <$>
      drawHybridMask (S.prm n) r x kept)).support) :
    ListBound K (ListBound K (NatWordBound K)) z.1 ∧ ListBound K (NatWordBound K) z.2 := by
  let P := S.prm n
  have hprime := prime_of_mem_transition_rList S n r hr
  let : NeZero r := ⟨hprime.ne_zero⟩
  have hrlt : r < 2 ^ P.t := Sanity.Params.Rlist_lt_two_pow_t S.alpha S.theta S.delta' n
    hTests.t_ge r ((mem_parameter_Rlist_iff S n r).mp hr)
  rw [exactEval_drawHybridMask_public hSamplers S n r hTests hr,
    maskOutputLaw, PMF.mem_support_bind_iff] at hz
  obtain ⟨A, _, hz⟩ := hz
  cases kept
  · simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff] at hz
    obtain ⟨u, _, rfl⟩ := hz
    exact rowBound_of_field hrlt ht hd ht (A, u)
  · simp only [↓reduceIte, PMF.mem_support_map_iff] at hz
    obtain ⟨f, _, rfl⟩ := hz
    exact rowBound_of_field hrlt ht hd ht (A, _)

/-- Uniform bound on the dimensions of the auxiliary view and its scalar encodings. -/
def maskAuxWidth (P : SchemeParams) (n L : ℕ) : ℕ :=
  (L + 1) + P.Gamma + (4 * P.t + 1) + P.Rlist.length +
    (4 * (P.nstar + P.Rlist.length) + 1) + 2 * (n + 2)

private theorem maskAuxWidth_bounds (hAdmissible : Statements.lem_admissible)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) :
    let P := S.prm n
    let K := maskAuxWidth P n L
    (L + 1 ≤ K) ∧ (P.Gamma ≤ K) ∧ (4 * P.t ≤ K) ∧
      ((rList P.toTransitionParams).length ≤ K) ∧
      (∀ r, P.d r ≤ K) ∧ (monomialSets P.toTransitionParams).length ≤ K := by
  dsimp only
  have hR : (rList (S.tp n)).length ≤ (S.prm n).Rlist.length := by
    rw [rList, Finset.length_sort]
    exact List.toFinset_card_le _
  have hadm := (hAdmissible S.alpha S.theta S.delta' n).2 hTests
  have hJ : (monomialSets (S.tp n)).length < 2 * (n + 2) := by
    rw [Lib.Efficiency.length_monomialSets]
    exact Nat.lt_of_le_of_lt hadm.2.2.1 hadm.2.2.2
  have hD := Lib.Efficiency.d_le (S.prm n)
  unfold maskAuxWidth
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_⟩
  · change (rList (S.tp n)).length ≤ _
    omega
  · intro r
    have := hD r
    omega
  · change (monomialSets (S.tp n)).length ≤ _
    omega

private def MaskTransitionBound (R K : ℕ) (data : TransitionData) : Prop :=
  NatWordBound K data.N ∧ NatWordBound K data.N' ∧
    (data.A.length = R ∧ ListBound K (ListBound K (ListBound K (NatWordBound K))) data.A) ∧
    (data.y.length = R ∧ ListBound K (ListBound K (NatWordBound K)) data.y) ∧
    ListBound K (NatWordBound K) data.monomials

private theorem exactEval_drawHybridMonomials_bound (hSamplers : Statements.lem_samplers)
    (P : SchemeParams) (i j cut : ℕ) {K N : ℕ} (hN : IsModulus P.t N) (ht : 4 * P.t ≤ K)
    (hJ : (monomialSets P.toTransitionParams).length ≤ K) (f : List (List ℕ)) {cs : List ℕ}
    (hc : cs ∈ (DrawComp.exactEval (drawHybridMonomials P i j cut N f)).support) :
    ListBound K (NatWordBound K) cs := by
  rw [drawHybridMonomials] at hc
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hc
  refine ⟨by simpa only [hlen, List.length_zipIdx] using hJ, ?_⟩
  intro c hc
  obtain ⟨q, _, hq⟩ := hmem c hc
  exact natWordBound_of_lt (exactEval_drawHybridEncrypt_lt hSamplers hN _ _ hq) ht

private theorem exactEval_drawMaskHybridTransition_bound (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n : ℕ) (hTests : S.Tests n)
    (i j cut : ℕ) {K N N' : ℕ}
    (hN : IsModulus (S.prm n).t N) (hN' : IsModulus (S.prm n).t N')
    (ht : 4 * (S.prm n).t ≤ K) (hR : (rList (S.tp n)).length ≤ K)
    (hD : ∀ r, (S.prm n).d r ≤ K) (hJ : (monomialSets (S.tp n)).length ≤ K)
    {data : TransitionData}
    (hd : data ∈ (DrawComp.exactEval (drawMaskHybridTransition (S.prm n) i j cut N N')).support) :
    MaskTransitionBound (rList (S.tp n)).length K data := by
  rw [drawMaskHybridTransition, exactEval_bind, PMF.mem_support_bind_iff] at hd
  obtain ⟨m, hm, hd⟩ := hd
  rw [exactEval_bind, PMF.mem_support_bind_iff] at hd
  obtain ⟨mons, hmons, hd⟩ := hd
  rw [exactEval_pure, PMF.mem_support_pure_iff] at hd
  subst data
  have hmons' := exactEval_drawHybridMonomials_bound hSamplers (S.prm n) i j cut hN' ht hJ _ hmons
  rw [drawHybridMasked, exactEval_bind, PMF.mem_support_bind_iff] at hm
  obtain ⟨rows, hrows, hm⟩ := hm
  rw [exactEval_pure, PMF.mem_support_pure_iff] at hm
  subst m
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hrows
  have hlen' : rows.length = (rList (S.tp n)).length := by
    simpa only [List.length_zipIdx, LevelledSetup.tp] using hlen
  have hrows' : ListBound K (fun row : List (List ℕ) × List ℕ × List ℕ =>
      ListBound K (ListBound K (NatWordBound K)) row.1 ∧
        ListBound K (NatWordBound K) row.2.2) rows := by
    refine ⟨hlen'.trans_le hR, ?_⟩
    intro row hr
    obtain ⟨p, hp, hrow⟩ := hmem row hr
    have hp' : p.1 ∈ rList (S.tp n) := List.fst_mem_of_mem_zipIdx hp
    apply exactEval_drawHybridMask_bound hSamplers S n hTests hp' ht (hD p.1) _ _
      (z := (row.1, row.2.2))
    rw [exactEval_map, PMF.mem_support_map_iff]
    exact ⟨row, hrow, rfl⟩
  exact ⟨natWordBound_of_lt (mod_lt hN) ht, natWordBound_of_lt (mod_lt hN') ht,
    ⟨by simpa only [List.length_map] using hlen', hrows'.map _ (fun _ h => h.1)⟩,
    ⟨by simpa only [List.length_map] using hlen', hrows'.map _ (fun _ h => h.2)⟩, hmons'⟩

private theorem exactEval_drawMaskAuxTransition_bound (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n : ℕ) (hTests : S.Tests n)
    (s : MaskSlot) {K N N' : ℕ}
    (hN : IsModulus (S.prm n).t N) (hN' : IsModulus (S.prm n).t N')
    (ht : 4 * (S.prm n).t ≤ K) (hR : (rList (S.tp n)).length ≤ K)
    (hD : ∀ r, (S.prm n).d r ≤ K) (hJ : (monomialSets (S.tp n)).length ≤ K)
    {data : TransitionData}
    (hd : data ∈ (DrawComp.exactEval (drawMaskAuxTransition (S.prm n) s N N')).support) :
    MaskTransitionBound (rList (S.tp n)).length K data := by
  rw [drawMaskAuxTransition, drawMaskTransitionRows, exactEval_bind, PMF.mem_support_bind_iff] at hd
  obtain ⟨rows, hrows, hd⟩ := hd
  rw [exactEval_bind, PMF.mem_support_bind_iff] at hd
  obtain ⟨mons, hmons, hd⟩ := hd
  rw [exactEval_pure, PMF.mem_support_pure_iff] at hd
  subst data
  have hmons' := exactEval_drawHybridMonomials_bound hSamplers (S.prm n) s.layer s.transition
    (s.index (S.prm n)) hN' ht hJ _ hmons
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hrows
  have hlen' : rows.length = (rList (S.tp n)).length := by
    simpa only [List.length_range, LevelledSetup.tp] using hlen
  have hrows' : ListBound K (fun z : MaskOutput =>
      ListBound K (ListBound K (NatWordBound K)) z.1 ∧ ListBound K (NatWordBound K) z.2) rows := by
    refine ⟨hlen'.trans_le hR, ?_⟩
    intro row hr
    obtain ⟨j, hj, hrow⟩ := hmem row hr
    by_cases he : j = s.primeIndex
    · simp only [ite_eq_left he, exactEval_pure, PMF.mem_support_pure_iff] at hrow
      subst row
      exact ⟨by simp [ListBound], by simp [ListBound]⟩
    · simp only [ite_eq_right he, drawMaskPublicRow] at hrow
      have hj' := List.mem_range.mp hj
      have hr' : (rList (S.tp n)).getD j 3 ∈ rList (S.tp n) := by
        change (rList (S.prm n).toTransitionParams).getD j 3 ∈ _
        rw [List.getD_eq_getElem _ _ hj']
        exact List.getElem_mem hj'
      exact exactEval_drawHybridMask_bound hSamplers S n hTests hr' ht (hD _) _ _ hrow
  exact ⟨natWordBound_of_lt (mod_lt hN) ht, natWordBound_of_lt (mod_lt hN') ht,
    ⟨by simpa only [List.length_map] using hlen', hrows'.map _ (fun _ h => h.1)⟩,
    ⟨by simpa only [List.length_map] using hlen', hrows'.map _ (fun _ h => h.2)⟩, hmons'⟩

private structure MaskEvalKeyBound (L Γ R K : ℕ) (key : EvalKey) : Prop where
  boundary : ListBound K (NatWordBound K) key.boundary
  inner : ListBound K (ListBound K (NatWordBound K)) key.inner
  bits : ListBound K (ListBound K (NatWordBound K)) key.keyBits
  transitions_length : key.transitions.length = L
  transitions : ListBound K (fun layer =>
    layer.length = Γ ∧ ListBound K (MaskTransitionBound R K) layer) key.transitions

private structure MaskViewBound (P : SchemeParams) (L K : ℕ) (v : View) : Prop where
  publicKey : ∀ N, v.pk = .modulus N → NatWordBound K N
  evaluationKey : ∀ key, v.evk = .key key →
    MaskEvalKeyBound L P.Gamma (rList P.toTransitionParams).length K key
  challenge : v.challenge.length ≤ K

private theorem exactEval_drawMaskAuxLayer_bound (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n : ℕ) (hTests : S.Tests n) (s : MaskSlot) {K i : ℕ}
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) (hN : ∀ j ≤ (S.prm n).Gamma, IsModulus (S.prm n).t (Nm i j))
    (hΓ : (S.prm n).Gamma ≤ K) (ht : 4 * (S.prm n).t ≤ K) (hR : (rList (S.tp n)).length ≤ K)
    (hD : ∀ r, (S.prm n).d r ≤ K) (hJ : (monomialSets (S.tp n)).length ≤ K)
    {layer : List ℕ × List TransitionData}
    (h : layer ∈ (DrawComp.exactEval (drawMaskAuxLayer (S.prm n) s M Nm i)).support) :
    ListBound K (NatWordBound K) layer.1 ∧ layer.2.length = (S.prm n).Gamma ∧
      ListBound K (MaskTransitionBound (rList (S.tp n)).length K) layer.2 := by
  rw [drawMaskAuxLayer, drawMaskLayer, exactEval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨bits, hbits, h⟩ := h
  rw [exactEval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨keys, hkeys, h⟩ := h
  rw [exactEval_pure, PMF.mem_support_pure_iff] at h
  subst layer
  rw [drawHybridKeyBits] at hbits
  obtain ⟨hbitsLen, hbitsMem⟩ := exactEval_mapM_shape hbits
  obtain ⟨hkeysLen, hkeysMem⟩ := exactEval_mapM_shape hkeys
  have hb : ListBound K (NatWordBound K) bits := by
    refine ⟨by simpa only [hbitsLen, List.length_range] using ht, ?_⟩
    intro c hc
    obtain ⟨_, _, hk⟩ := hbitsMem c hc
    exact natWordBound_of_lt (exactEval_drawHybridEncrypt_lt hSamplers (hN 0 (Nat.zero_le _)) _ _ hk) ht
  have hlen : keys.length = (S.prm n).Gamma := by
    simpa only [List.length_range] using hkeysLen
  refine ⟨hb, hlen, hlen.trans_le hΓ, ?_⟩
  intro data hd
  obtain ⟨j, hj, hd'⟩ := hkeysMem data hd
  have hj' := List.mem_range.mp hj
  by_cases hAt : i = s.layer ∧ j = s.transition
  · simp only [ite_eq_left hAt] at hd'
    exact exactEval_drawMaskAuxTransition_bound hSamplers S n hTests s
      (hN j hj'.le) (hN (j + 1) hj') ht hR hD hJ hd'
  · simp only [ite_eq_right hAt] at hd'
    exact exactEval_drawMaskHybridTransition_bound hSamplers S n hTests i j (s.index (S.prm n))
      (hN j hj'.le) (hN (j + 1) hj') ht hR hD hJ hd'

private theorem exactEval_drawMaskAuxAt_bound (hSamplers : Statements.lem_samplers)
    (hAdmissible : Statements.lem_admissible)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (b : Bool) (s : MaskSlot)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ)
    (hM : ∀ i < L + 1, IsModulus (S.prm n).t (M i))
    (hN : ∀ i < L, ∀ j ≤ (S.prm n).Gamma, IsModulus (S.prm n).t (Nm i j))
    {v : View} (hv : v ∈ (DrawComp.exactEval (drawMaskAuxAt (S.prm n) L b s M Nm)).support) :
    MaskViewBound (S.prm n) L (maskAuxWidth (S.prm n) n L) v := by
  let P := S.prm n
  let K := maskAuxWidth P n L
  obtain ⟨hL, hΓ, ht, hR, hD, hJ⟩ := maskAuxWidth_bounds hAdmissible S n L hTests
  rw [drawMaskAuxAt, exactEval_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨c, _, hv⟩ := hv
  rw [exactEval_bind, PMF.mem_support_bind_iff] at hv
  obtain ⟨layers, hlayers, hv⟩ := hv
  rw [exactEval_pure, PMF.mem_support_pure_iff] at hv
  subst v
  obtain ⟨hlen, hmem⟩ := exactEval_mapM_shape hlayers
  have hlen' : layers.length = L := by simpa only [List.length_range] using hlen
  have hb : ListBound K (NatWordBound K) ((List.range (L + 1)).map M) := by
    refine ⟨by simpa only [List.length_map, List.length_range] using hL, ?_⟩
    intro N hN'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hN'
    exact natWordBound_of_lt (mod_lt (hM i (List.mem_range.mp hi))) ht
  have hi : ListBound K (ListBound K (NatWordBound K))
      ((List.range L).map fun i => (List.range P.Gamma).map (Nm i)) := by
    refine ⟨by simpa only [List.length_map, List.length_range] using hL.trans' (Nat.le_succ L), ?_⟩
    intro row hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
    refine ⟨by simpa only [List.length_map, List.length_range] using hΓ, ?_⟩
    intro N hN'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hN'
    exact natWordBound_of_lt (mod_lt (hN i (List.mem_range.mp hi) j (List.mem_range.mp hj).le)) ht
  have hl : ListBound K (fun layer : List ℕ × List TransitionData =>
      ListBound K (NatWordBound K) layer.1 ∧ layer.2.length = P.Gamma ∧
        ListBound K (MaskTransitionBound (rList P.toTransitionParams).length K) layer.2) layers := by
    refine ⟨hlen'.trans_le (hL.trans' (Nat.le_succ L)), ?_⟩
    intro layer hl
    obtain ⟨i, hi, h⟩ := hmem layer hl
    exact exactEval_drawMaskAuxLayer_bound hSamplers S n hTests s M Nm
      (hN i (List.mem_range.mp hi)) hΓ ht hR hD hJ h
  constructor
  · intro N hN'
    have he : M 0 = N := PublicKey.modulus.inj hN'
    subst N
    exact natWordBound_of_lt (mod_lt (hM 0 (Nat.zero_lt_succ L))) ht
  · intro ek he
    have hk := EvaluationKey.key.inj he
    subst ek
    exact ⟨hb, hi, hl.map _ (fun _ h => h.1),
      by simpa only [List.length_map] using hlen', hl.map _ (fun _ h => h.2)⟩
  · simpa only [maskHybridViewAt, writeBits, List.length_ofFn] using ht

private def MaskShiftBound (t K : ℕ) (shift : List ℕ) : Prop :=
  shift.length = 4 * t ∧ ListBound K (NatWordBound K) shift

private theorem maskShift_bound {t K : ℕ} (ht : 4 * t + 1 ≤ K) (x : ℕ → Bool) :
    MaskShiftBound t K (maskShift t x) := by
  refine ⟨List.length_ofFn, by simpa only [maskShift, List.length_ofFn] using ht.trans' (Nat.le_succ _), ?_⟩
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  cases x i <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (show (encNat 0).length ≤ 1 by decide).trans (by omega)
  · exact (show (encNat 1).length ≤ 1 by decide).trans (by omega)

private theorem zeroShift_bound {t K : ℕ} (ht : 4 * t + 1 ≤ K) :
    MaskShiftBound t K (List.replicate (4 * t) 0) := by
  simpa only [maskShift, Bool.false_eq_true, ↓reduceIte, List.ofFn_const] using
    maskShift_bound ht (fun _ => false)

private theorem exactEval_drawMaskAux_bound (hSamplers : Statements.lem_samplers)
    (hAdmissible : Statements.lem_admissible)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (b : Bool) (s : MaskSlot)
    {aux : View × List ℕ} (haux : aux ∈ (DrawComp.exactEval (drawMaskAux S n L b s)).support) :
    let P := S.prm n
    let K := maskAuxWidth P n L
    MaskViewBound P L K aux.1 ∧ MaskShiftBound P.t K aux.2 := by
  dsimp only
  let P := S.prm n
  let K := maskAuxWidth P n L
  have ht : 4 * P.t + 1 ≤ K := by unfold K maskAuxWidth; omega
  have hdummy :
      MaskViewBound P L K ⟨.modulus 0, .zero, List.replicate (4 * P.t) false⟩ := by
    constructor
    · intro N hN
      have he : 0 = N := PublicKey.modulus.inj hN
      subst N
      exact (show (encNat 0).length ≤ 1 by decide).trans (by omega)
    · intro key hk
      cases hk
    · simp only [List.length_replicate]
      omega
  rw [drawMaskAux, ite_eq_left hTests, exactEval_bind, PMF.mem_support_bind_iff] at haux
  obtain ⟨bnd, hbnd, haux⟩ := haux
  rw [exactEval_bind, PMF.mem_support_bind_iff] at haux
  obtain ⟨inn, hinn, haux⟩ := haux
  cases hb : bnd.mapM id with
  | none =>
    simp only [hb, exactEval_pure, PMF.mem_support_pure_iff] at haux
    subst aux
    exact ⟨hdummy, zeroShift_bound ht⟩
  | some bs =>
    cases hi : inn.mapM (·.mapM id) with
    | none =>
      simp only [hb, hi, exactEval_pure, PMF.mem_support_pure_iff] at haux
      subst aux
      exact ⟨hdummy, zeroShift_bound ht⟩
    | some ins =>
      simp only [hb, hi, exactEval_bind, PMF.mem_support_bind_iff] at haux
      obtain ⟨v, hv, haux⟩ := haux
      rw [exactEval_pure, PMF.mem_support_pure_iff] at haux
      subst aux
      let M := fun i => modOf (bs.getD i (0, 0))
      let Nm := fun i h => if h < P.Gamma then modOf ((ins.getD i []).getD h (0, 0)) else M (i + 1)
      obtain ⟨hbs, hmod⟩ := exactEval_drawModulus_row hSamplers hTests.t_ge hbnd hb
      obtain ⟨hins, hrow⟩ := exactEval_drawModulus_rows hSamplers hTests.t_ge hinn hi
      have hM : ∀ i < L + 1, IsModulus P.t (M i) := fun i h =>
        forall_of_getD bs i (0, 0) (hbs ▸ h) hmod
      have hN : ∀ i < L, ∀ j ≤ P.Gamma, IsModulus P.t (Nm i j) := by
        intro i him j hj
        by_cases hlt : j < P.Gamma
        · have h := forall_of_getD ins i [] (hins ▸ him) hrow
          simp only [Nm, ite_eq_left hlt]
          exact forall_of_getD _ _ (0, 0) (h.1 ▸ hlt) h.2
        · simp only [Nm, ite_eq_right hlt]
          exact hM (i + 1) (by omega)
      exact ⟨exactEval_drawMaskAuxAt_bound hSamplers hAdmissible S n L hTests b s M Nm hM hN hv,
        maskShift_bound ht _⟩

/-- Replaying any challenge into a supported auxiliary view fills the same matrix and vector
as the exact chain sampler. -/
theorem replayMaskWord_of_mem_drawMaskAux (hSamplers : Statements.lem_samplers)
    (hAdmissible : Statements.lem_admissible)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (b : Bool) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L)
    {aux : View × List ℕ} (haux : aux ∈ (DrawComp.exactEval (drawMaskAux S n L b s)).support)
    (A : List (List ℕ)) (y : List ℕ) :
    replayMaskWord (MaskWordContext.ofView aux.1 s) A y =
      encodeView (patchMaskView aux.1 s A y) := by
  have h := (exactEval_drawMaskAux_bound hSamplers hAdmissible S n L hTests b s haux).1
  by_cases hkey : ∃ key, aux.1.evk = .key key
  · obtain ⟨key, he⟩ := hkey
    have hk := h.evaluationKey key he
    have hl : s.layer < key.transitions.length := by rw [hk.transitions_length]; exact hs.1
    have ht := forall_of_getD key.transitions s.layer [] hl hk.transitions.2
    have hj : s.transition < (key.transitions.getD s.layer []).length := by
      rw [ht.1]
      exact hs.2.1
    have hd := forall_of_getD _ s.transition default hj ht.2.2
    apply replayMaskWord_ofView he hl hj
    · rw [hd.2.2.1.1]
      exact hs.2.2
    · rw [hd.2.2.2.1.1]
      exact hs.2.2
  · exact replayMaskWord_ofView_of_noKey hkey A y

private def framedBound (K u : ℕ) : ℕ := K * (2 * u + 1)

private theorem length_encList_le_framedBound {α : Type} {K u : ℕ} {xs : List α}
    (enc : α ↪ List Bool) (hb : ListBound K (fun x => (enc x).length ≤ u) xs) :
    (encList enc xs).length ≤ framedBound K u :=
  (length_encList_le enc xs hb.2).trans (Nat.mul_le_mul_right _ hb.1)

private theorem ListBound.of_sublist {α : Type} {K : ℕ} {P : α → Prop} {xs ys : List α}
    (h : ListBound K P ys) (hs : xs.Sublist ys) : ListBound K P xs :=
  ⟨hs.length_le.trans h.1, fun _ hx => h.2 _ (hs.subset hx)⟩

private theorem ListBound.imp {α : Type} {K : ℕ} {P Q : α → Prop} {xs : List α}
    (h : ListBound K P xs) (hq : ∀ a, P a → Q a) : ListBound K Q xs :=
  ⟨h.1, fun a ha => hq a (h.2 a ha)⟩

private theorem length_encNatVector_le {K : ℕ} {xs : List ℕ}
    (h : ListBound K (NatWordBound K) xs) :
    (encList encNat xs).length ≤ framedBound K K :=
  length_encList_le_framedBound _ h

private theorem length_encNatMatrix_le {K : ℕ} {xs : List (List ℕ)}
    (h : ListBound K (ListBound K (NatWordBound K)) xs) :
    (encList (encList encNat) xs).length ≤ framedBound K (framedBound K K) :=
  length_encList_le_framedBound _ (h.imp fun _ => length_encNatVector_le)

private theorem length_encNatMatrices_le {K : ℕ} {xs : List (List (List ℕ))}
    (h : ListBound K (ListBound K (ListBound K (NatWordBound K))) xs) :
    (encList (encList (encList encNat)) xs).length ≤ framedBound K (framedBound K (framedBound K K)) :=
  length_encList_le_framedBound _ (h.imp fun _ => length_encNatMatrix_le)

private def transitionWordBound (K : ℕ) : ℕ :=
  16 * (2 * K + framedBound K (framedBound K (framedBound K K)) +
    framedBound K (framedBound K K) + framedBound K K + 1)

private theorem length_encMaskTransition_le {R K : ℕ} {data : TransitionData}
    (h : MaskTransitionBound R K data) :
    (encTransitionData data).length ≤ transitionWordBound K := by
  obtain ⟨hN, hN', hA, hy, hm⟩ := h
  change (encNat data.N).length ≤ K at hN
  change (encNat data.N').length ≤ K at hN'
  have hA' := length_encNatMatrices_le hA.2
  have hy' := length_encNatMatrix_le hy.2
  have hm' := length_encNatVector_le hm
  unfold transitionWordBound
  enc_len [encTransitionData_apply]

private def contextWordBound (K : ℕ) : ℕ :=
  let U := framedBound K K
  let V := framedBound K U
  let W := framedBound K V
  let T := transitionWordBound K
  let E := framedBound K (framedBound K T)
  1024 * (K + U + V + W + T + E + 1)

private theorem length_encMaskWordContext_le {P : SchemeParams} {L K : ℕ} {v : View}
    (hv : MaskViewBound P L K v) {s : MaskSlot} (hs : s.Valid P L) :
    (encMaskWordContext (MaskWordContext.ofView v s)).length ≤ contextWordBound K := by
  have hp : (encPublicKey v.pk).length ≤ K + 1 := by
    cases he : v.pk with
    | empty => exact (show (encPublicKey .empty).length ≤ 1 by decide).trans (by omega)
    | modulus N =>
      have hN : (encNat N).length ≤ K := hv.publicKey N he
      enc_len [encPublicKey_apply, encPublicKey_toSum]
  have hc := hv.challenge
  have hd : (default : MaskWordContext) = ⟨false, [], [], [], [], [], [], [], [], [], [], []⟩ := rfl
  cases he : v.evk with
  | empty =>
    unfold contextWordBound
    have hev : (encEvaluationKey .empty).length ≤ 2 := by decide
    enc_len [MaskWordContext.ofView, he, encMaskWordContext_apply, encodeView, encPublicPart, hd]
  | zero =>
    unfold contextWordBound
    have hev : (encEvaluationKey .zero).length ≤ 2 := by decide
    enc_len [MaskWordContext.ofView, he, encMaskWordContext_apply, encodeView, encPublicPart, hd]
  | key ek =>
    have hkey := hv.evaluationKey ek he
    let layer := ek.transitions.getD s.layer []
    let data := layer.getD s.transition default
    let U := framedBound K K
    let V := framedBound K U
    let W := framedBound K V
    let T := transitionWordBound K
    let E := framedBound K (framedBound K T)
    let encRows := encList encNat
    let encMatrices := encList (encList encRows)
    let encVectors := encList encRows
    let encLayers := encList (encList encTransitionData)
    have hLayer : s.layer < ek.transitions.length := hkey.transitions_length ▸ hs.1
    have hl := forall_of_getD ek.transitions s.layer [] hLayer hkey.transitions.2
    have hTrans : s.transition < layer.length := hl.1 ▸ hs.2.1
    have hd := forall_of_getD layer s.transition default hTrans hl.2.2
    obtain ⟨hN, hN', hA, hy, hm⟩ := hd
    have hN₁ : (encNat data.N).length ≤ K := hN
    have hN₂ : (encNat data.N').length ≤ K := hN'
    have hb : (encList encNat ek.boundary).length ≤ U := length_encNatVector_le hkey.boundary
    have hIn : (encVectors ek.inner).length ≤ V := length_encNatMatrix_le hkey.inner
    have hBits : (encVectors ek.keyBits).length ≤ V := length_encNatMatrix_le hkey.bits
    have hLayers : (encLayers ek.transitions).length ≤ E := by
      apply length_encList_le_framedBound
      apply hkey.transitions.imp
      intro xs hx
      exact length_encList_le_framedBound _ (hx.2.imp fun _ => length_encMaskTransition_le)
    have hLayerLen : (encList encTransitionData layer).length ≤ framedBound K T :=
      length_encList_le_framedBound _ (hl.2.imp fun _ => length_encMaskTransition_le)
    have hLayersBefore : (encLayers (ek.transitions.take s.layer)).length ≤ E :=
      (length_encList_sublist _ (List.take_sublist _ _)).trans hLayers
    have hLayersAfter : (encLayers (ek.transitions.drop (s.layer + 1))).length ≤ E :=
      (length_encList_sublist _ (List.drop_sublist _ _)).trans hLayers
    have hTransBefore : (encList encTransitionData (layer.take s.transition)).length ≤ framedBound K T :=
      (length_encList_sublist _ (List.take_sublist _ _)).trans hLayerLen
    have hTransAfter : (encList encTransitionData (layer.drop (s.transition + 1))).length ≤ framedBound K T :=
      (length_encList_sublist _ (List.drop_sublist _ _)).trans hLayerLen
    have hMatricesBefore : (encMatrices (data.A.take s.primeIndex)).length ≤ W :=
      length_encNatMatrices_le (hA.2.of_sublist (List.take_sublist _ _))
    have hMatricesAfter : (encMatrices (data.A.drop (s.primeIndex + 1))).length ≤ W :=
      length_encNatMatrices_le (hA.2.of_sublist (List.drop_sublist _ _))
    have hVectorsBefore : (encVectors (data.y.take s.primeIndex)).length ≤ V :=
      length_encNatMatrix_le (hy.2.of_sublist (List.take_sublist _ _))
    have hVectorsAfter : (encVectors (data.y.drop (s.primeIndex + 1))).length ≤ V :=
      length_encNatMatrix_le (hy.2.of_sublist (List.drop_sublist _ _))
    have hm' : (encRows data.monomials).length ≤ U := length_encNatVector_le hm
    have hE : framedBound K T ≤ E := by
      have hlen := hkey.transitions.1
      rw [hkey.transitions_length] at hlen
      have hK : 0 < K := (Nat.zero_lt_of_lt hs.1).trans_le hlen
      change framedBound K T ≤ K * (2 * framedBound K T + 1)
      exact (by omega : framedBound K T ≤ 2 * framedBound K T + 1).trans
        (Nat.le_mul_of_pos_left _ hK)
    change (encMaskWordContext (MaskWordContext.ofView v s)).length ≤
      1024 * (K + U + V + W + T + E + 1)
    dsimp only [encRows, encMatrices, encVectors, encLayers, data, layer] at hN₁ hN₂ hIn hBits hLayersBefore hLayersAfter hTransBefore hTransAfter hMatricesBefore hMatricesAfter hVectorsBefore hVectorsAfter hm'
    enc_len [MaskWordContext.ofView, he, encMaskWordContext_apply]

/-- A polynomial bound on the advice needed to return one supported auxiliary output
at a valid mask slot. -/
theorem exists_polynomial_drawMaskAux_advice_length_le (hSamplers : Statements.lem_samplers)
    (hAdmissible : Statements.lem_admissible) (hAsymptotics : Statements.lem_param_asymptotics)
    (S : LevelledSetup) {εD δ εL : ℝ} (htemplate : IsTemplate εD δ εL S.alpha S.theta S.delta')
    (L : ℕ → ℕ) (hL : PolynomiallyBounded L) (b : Bool)
    (loc : ℕ → MaskSlot) :
    ∃ K : ℕ → ℕ, PolynomiallyBounded K ∧
      ∀ n, S.Tests n → (loc n).Valid (S.prm n) (L n) →
        ∀ aux ∈ (DrawComp.exactEval (drawMaskAux S n (L n) b (loc n))).support,
          (encProd encBits (encList encNat)
            (encMaskWordContext (MaskWordContext.ofView aux.1 (loc n)), aux.2)).length ≤ K n := by
  let width n := maskAuxWidth (S.prm n) n (L n)
  let K n := 2 * contextWordBound (width n) + 1 + framedBound (width n) (width n)
  have ht := Lib.Efficiency.polynomiallyBounded_t S
  have hΓ : PolynomiallyBounded (fun n => (S.prm n).Gamma) := by
    have h : PolynomiallyBounded (fun n => 9 * (64 * ((S.prm n).t + 1)) ^ 3 + 1) := by fun_prop
    refine h.mono_of_le fun n => ?_
    rw [LevelledSetup.prm, Sanity.Params.Gamma_eq]
    let z := 64 * ((params S.alpha S.theta S.delta' n).t + 1)
    change 9 * Nat.clog 2 z ^ 3 + 1 ≤ 9 * z ^ 3 + 1
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 9
      (Nat.pow_le_pow_left (Lib.Efficiency.clog_two_le_self z) 3)) 1
  have hD := Lib.Efficiency.polynomiallyBounded_nstar S
  have hR : PolynomiallyBounded (fun n => (S.prm n).Rlist.length) := by
    apply hD.mono
    filter_upwards [tests_eventually hAsymptotics S htemplate] with n hn
    exact hn.R_card.le
  have hw : PolynomiallyBounded width := by
    unfold width maskAuxWidth
    fun_prop
  refine ⟨K, ?_, ?_⟩
  · let c := PolynomiallyBounded.const
    have hf {u : ℕ → ℕ} (hu : PolynomiallyBounded u) :
        PolynomiallyBounded (fun n => framedBound (width n) (u n)) :=
      hw.mul (((c 2).mul hu).add (c 1))
    have hU := hf hw
    have hV := hf hU
    have hW := hf hV
    have hT : PolynomiallyBounded (fun n => transitionWordBound (width n)) :=
      (c 16).mul ((((((c 2).mul hw).add hW).add hV).add hU).add (c 1))
    have hE := hf (hf hT)
    have hctx : PolynomiallyBounded (fun n => contextWordBound (width n)) :=
      (c 1024).mul ((((((hw.add hU).add hV).add hW).add hT).add hE).add (c 1))
    exact (((c 2).mul hctx).add (c 1)).add hU
  · intro n hTests hLoc aux haux
    obtain ⟨hv, hs⟩ :=
      exactEval_drawMaskAux_bound hSamplers hAdmissible S n (L n) hTests b (loc n) haux
    have hview := length_encMaskWordContext_le hv hLoc
    have hshift := length_encNatVector_le hs.2
    simp only [length_encProd, encBits_apply, K]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hview) 1) hshift

end LevelledHE.Lib.Security

end
