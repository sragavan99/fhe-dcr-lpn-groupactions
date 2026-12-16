module

public import LevelledHE.Lib.SecurityFill.ChainReplacement
public import LevelledHE.Lib.SecurityFill.PaillierStep
public import LevelledHE.Lib.Security.MaskChain
import LevelledHE.Sanity.Chain
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Cslib.Probability Lib.Security Lib.SecureAlt

private theorem getD_range_map {α : Type} (d : α) (f : ℕ → α) {i n : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map, List.length_range] using hi),
    List.getElem_map, List.getElem_range]

private theorem getD_support_range_mapM {α : Type} {n i : ℕ} (hi : i < n) (d : α)
    {xs : List α} {f : ℕ → DrawComp α}
    (hxs : xs ∈ OracleComp.supportWith (fun _ => Set.univ) ((List.range n).mapM f)) :
    xs.getD i d ∈ OracleComp.supportWith (fun _ => Set.univ) (f i) := by
  have h := Sanity.Chain.forall₂_of_mem_supportWith_mapM f (List.range n) xs hxs
  have hn : xs.length = n := by simpa only [List.length_range] using h.length_eq.symm
  have hi' : i < xs.length := hn ▸ hi
  have hi'' : i < (List.range n).length := by simpa only [List.length_range] using hi
  simpa only [List.getElem_range, List.getD_eq_getElem _ _ hi'] using
    Sanity.Chain.forall₂_getElem h i hi'' hi'

private theorem drawBodyTransition_target {P : SchemeParams} {i h cut N N' : ℕ}
    {x : ℕ → Bool} {cipher : CipherRule} {d : TransitionData}
    (hd : d ∈ OracleComp.supportWith (fun _ => Set.univ) (drawBodyTransition P i h cut N N' x cipher)) :
    d.N' = N' := by
  unfold drawBodyTransition at hd
  obtain ⟨m, mons, rfl⟩ := Sanity.Chain.exists_of_mem_supportWith_mk hd
  rfl

private theorem drawPaillierBody_receivingModulus {P : SchemeParams} {L : ℕ} (b : Bool) (cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (cipher : CipherRule) (s : PaillierSlot) (hs : s.Valid P L)
    (v : View) (hv : v ∈ (drawPaillierBody P L b cut pub priv cipher).exactEval.support) :
    ∀ ek, v.evk = .key ek → replacementModulus (paillierPosition s) ek =
      pub (paillierModulusPlace P s) := by
  have hv' := Sanity.Chain.mem_supportWith_of_exactEval hv
  unfold drawPaillierBody at hv'
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv'
  obtain ⟨c, _, layers, hLayers, rfl⟩ := hv'
  intro ek hek
  injection hek with he
  subst ek
  cases s with
  | challenge =>
    exact getD_range_map 0 (fun i => pub (.boundary i)) (Nat.zero_lt_succ L)
  | keyBit i j =>
    have hiL := hs.1
    simp only [paillierPosition, replacementModulus, paillierModulusPlace]
    rw [getD_range_map [] _ hiL]
    by_cases hΓ : 0 < P.Gamma
    · exact getD_range_map _ _ hΓ
    · have hΓ0 : P.Gamma = 0 := by omega
      simp only [hΓ0, List.range_zero, List.map_nil, List.getD_nil, transitionModulusPlace, Nat.lt_irrefl,
        ite_false]
      exact getD_range_map _ _ (Nat.succ_lt_succ hiL)
  | monomial i h j =>
    let f := fun k => drawBodyLayer P k cut pub priv cipher
    have hl := getD_support_range_mapM hs.1 ([], []) (f := f) hLayers
    have hi : i < layers.length := by
      have hsiz := (Sanity.Chain.forall₂_of_mem_supportWith_mapM f (List.range L) layers hLayers).length_eq
      rw [List.length_range] at hsiz
      exact hsiz ▸ hs.1
    have hg := Sanity.Chain.snd_mem_supportWith_pair hl
    change (layers.getD i ([], [])).2 ∈ OracleComp.supportWith (fun _ => Set.univ) _ at hg
    have hd := getD_support_range_mapM hs.2.1 default hg
    have htarget := drawBodyTransition_target hd
    simp only [paillierPosition, replacementModulus, paillierModulusPlace]
    change (((layers.map Prod.snd).getD i []).getD h default).N' = _
    rw [show [] = (Prod.snd (([], []) : List ℕ × List TransitionData)) from rfl, List.getD_map]
    exact htarget

private theorem exact_paillierTemplate_receivingModulus (P : SchemeParams) (v L : ℕ) (b : Bool)
    (s : PaillierSlot) (N : ℕ) (hs : s.Valid P L)
    (tmpl : View) (ht : tmpl ∈ (drawPaillierTemplate P v L b s N).exactEval.support) :
    ∀ ek, tmpl.evk = .key ek → replacementModulus (paillierPosition s) ek = N := by
  simp only [drawPaillierTemplate, exactEval_bind, PMF.mem_support_bind_iff] at ht
  obtain ⟨raw, _, hRaw⟩ := ht
  cases he : collectModulusTable raw with
  | none =>
    simp only [he, exactEval_pure, PMF.support_pure, Set.mem_singleton_iff] at hRaw
    subst tmpl
    intro ek hk
    cases hk
  | some table =>
    simp only [he] at hRaw
    have h := drawPaillierBody_receivingModulus b (s.index P)
      (readModulusTable table.1 table.2 (paillierModulusPlace P s) N)
      (rawTableModulus table.1 table.2) (paillierCipherRule P s (fun _ m => pure m)) s hs tmpl hRaw
    simpa only [readModulusTable, ite_true] using h

set_option maxHeartbeats 1200000 in
theorem paillier_adjacent_replacement (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (s : PaillierSlot) (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L) :
    let P := S.prm lam
    (chainHybrid S lam L b (s.index P + 1)).exactEval.bind
      (replaceChainValue P.t (paillierPosition s)) = (chainHybrid S lam L b (s.index P)).exactEval := by
  let P := S.prm lam
  have hN (m : BalancedModulus.Desc) (hm : m ∈ (dcrModulusLaw P.t).support) : IsModulus P.t m.modulus :=
    isModulus_of_mem_dcrModulusLaw lem_samplers hTests.t_ge hm
  have hm : (drawModulus P.t (logLam lam)).exactEval = (dcrModulusLaw P.t).map (fun d => some d.val) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩ := lem_samplers
    exact h _ _ hTests.t_ge
  have hReal := chainHybrid_exact_paillierTemplate lem_samplers S lam L b s hTests hs true hN hm
  have hRandom := chainHybrid_exact_paillierTemplate lem_samplers S lam L b s hTests hs false hN hm
  simp only [ite_true] at hReal
  simp only [Bool.false_eq_true, ite_false, add_zero] at hRandom
  dsimp only
  rw [hReal, hRandom]
  simp only [paillierTemplateLaw, PMF.bind_map, PMF.bind_bind, PMF.map_bind, PMF.map_comp,
    Function.comp_def, insertPaillierCiphertext_eq]
  apply PMF.bind_congr_on_support
  intro m hm'
  apply PMF.bind_congr_on_support
  intro tmpl ht
  rw [← PMF.bind_const
    (PMF.uniformOfFintype (ZMod (m.modulus ^ 2))ˣ)
    ((PMF.uniformOfFintype (ZMod (m.modulus ^ 2))ˣ).map
      fun u : (ZMod (m.modulus ^ 2))ˣ => tmpl.setChainCiphertext P.t (paillierPosition s)
        (paillierResponse m.modulus false u (readPaillierPlaintext s m.modulus b tmpl)))]
  apply congrArg (PMF.bind _)
  funext u
  rw [replaceChainValue_reinsertCiphertext _ m.modulus _ s tmpl
    (exact_paillierTemplate_receivingModulus P (logLam lam) L b s m.modulus hs tmpl ht)]
  have hpos := modulus_pos_of_isModulus (hN m hm')
  let _ : NeZero (m.modulus ^ 2) := ⟨(pow_pos hpos 2).ne'⟩
  rw [exactEval_drawUnit_eq_uniform lem_samplers P.t m.modulus (hN m hm'), PMF.map_comp]
  rfl

theorem mask_adjacent_replacement (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (s : MaskSlot) (hTests : S.Tests lam) (hs : s.Valid (S.prm lam) L) :
    let P := S.prm lam
    (chainHybrid S lam L b (s.index P + 1)).exactEval.bind
      (replaceChainValue P.t (maskPosition P s)) = (chainHybrid S lam L b (s.index P)).exactEval := by
  let P := S.prm lam
  let r := s.prime P
  have hp : r.Prime := prime_of_mem_transition_rList S lam r (MaskSlot.prime_mem_rList hs)
  let _ : NeZero r := ⟨hp.ne_zero⟩
  have hReal := chainHybrid_eq_maskChallenge lem_samplers S lam L hTests s hs b true
  have hRandom := chainHybrid_eq_maskChallenge lem_samplers S lam L hTests s hs b false
  simp only [MaskSlot.stepCut, Bool.toNat_true] at hReal
  simp only [MaskSlot.stepCut, Bool.toNat_false, add_zero] at hRandom
  dsimp only
  rw [hReal, hRandom]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
    maskChallengeLaw, maskOutputLaw, maskPosition, patchMaskView_eq, Bool.false_eq_true,
    ite_false, ite_true]
  apply congrArg (PMF.bind _)
  funext aux
  apply congrArg (PMF.bind _)
  funext A
  rw [← PMF.bind_const (cappedMask r (P.tau r) (P.d r) (P.w r))
    ((PMF.uniformOfFintype (Fin (4 * P.t) → ZMod r)).map
      fun u => aux.1.setChainMask s.layer s.transition s.primeIndex
        (maskOutputOfField r (4 * P.t) (P.d r) (A, u)).1
        (maskOutputOfField r (4 * P.t) (P.d r) (A, u)).2)]
  apply congrArg (PMF.bind _)
  funext f
  rw [replaceChainValue_reinsertMask]
  rw [exactEval_drawFieldVector_eq_uniform lem_samplers P.t r (4 * P.t) hp, PMF.map_comp]
  rfl

theorem chainSuffixLaw_eq_chainHybrid (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (hTests : S.Tests lam) (cut : ℕ) (hcut : cut ≤ chainSlots (S.prm lam) L) :
    chainSuffixLaw (S.prm lam).t (positions (S.prm lam) L) cut (S.chainView lam L b).exactEval =
      (chainHybrid S lam L b cut).exactEval := by
  apply chainSuffixLaw_eq_chainHybrid_of_adjacent _ _ _ _ _ _ hcut
  intro k hk
  let P := S.prm lam
  have hs := slotAt_valid P L k hk
  rw [getD_positions_slotAt P L k hk]
  cases he : slotAt P k with
  | inl s =>
    rw [he] at hs
    exact hs.2 ▸ paillier_adjacent_replacement S lam L b s hTests hs.1
  | inr s =>
    rw [he] at hs
    exact hs.2 ▸ mask_adjacent_replacement S lam L b s hTests hs.1

end LevelledHE.Lib.SecurityFill

end
