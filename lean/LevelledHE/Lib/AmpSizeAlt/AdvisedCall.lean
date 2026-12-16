module

public import LevelledHE.Defs.Adversary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Phase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map

/-!
# Tidy realization of a fixed advised test

Each coin selects the corresponding deterministic shadow transition. When the test halts, the
shadow tapes identify which cells to erase. The cleanup and input rewind therefore take time
linear in the original clock and the encoded input length.
-/

@[expose] public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Crypto Cslib.Probability
open Turing Turing.MultiTapeMachine Turing.MultiTapePTM Turing.MultiTapeTM

variable {k : ℕ} {Q : Type} {w : List Bool}

private def shadowed (M : MultiTapePTM k Bool Q) : MultiTapePTM (k + k) Bool (Option Q) where
  initial := none
  tr q inp work answer bit := ((M.withCoin bit).shadow false true).tr q inp work answer

private theorem withCoin_shadowed (M : MultiTapePTM k Bool Q) (bit : Bool) :
    (shadowed M).withCoin bit = (M.withCoin bit).shadow false true := rfl

private theorem step_shadowed_initial (M : MultiTapePTM k Bool Q) (bit : Bool) :
    (((shadowed M).withCoin bit).step ((shadowed M).initialConfig w)).tapes =
      Shadow.cfg false true (M.initialConfig w).tapes (fun _ => ∅) := by
  rw [step_toTM, withCoin_shadowed, toTM_shadow]
  exact Shadow.step_initCfg (tm := (M.withCoin bit).toTM)

private theorem step_shadowed_live (M : MultiTapePTM k Bool Q) (bit : Bool)
    (c : Config k Bool Q Empty w) (s : Config (k + k) Bool (Option Q) Empty w)
    (V : Fin k → Finset ℤ) (h : s.tapes = Shadow.cfg false true c.tapes V)
    {q : Q} (hq : c.tapes.state = some q) :
    (((shadowed M).withCoin bit).step s).tapes =
      Shadow.cfg false true (((M.withCoin bit).step c).tapes)
        (fun i => insert (c.tapes.workTapePos i) (V i)) := by
  rw [step_toTM, withCoin_shadowed, toTM_shadow, h, Shadow.step_cfg hq, step_toTM]

private theorem step_shadowed_halted (M : MultiTapePTM k Bool Q) (bit : Bool)
    (c : Config k Bool Q Empty w) (s : Config (k + k) Bool (Option Q) Empty w)
    (V : Fin k → Finset ℤ) (h : s.tapes = Shadow.cfg false true c.tapes V)
    (hq : c.tapes.state = none) :
    (((shadowed M).withCoin bit).step s).tapes =
      Shadow.cfg false true (((M.withCoin bit).step c).tapes) V := by
  have hs : s.tapes.state = none := by rw [h]; simp only [Shadow.cfg, hq, Option.map_none]
  simpa only [MultiTapeMachine.step, hq, hs] using h

/-- The recorded cells and the current cell form an interval containing the origin. Its ends
are within the number of steps taken, and all cells outside this interval are blank. -/
private def covered (c : Cfg k Bool Q w) (V : Fin k → Finset ℤ) (t : ℕ) : Prop :=
  ∀ i, ∃ l u : ℤ, insert (c.workTapePos i) (V i) = Finset.Icc l u ∧
    -(t : ℤ) ≤ l ∧ l ≤ 0 ∧ 0 ≤ u ∧ u ≤ t ∧
    ∀ y ∉ Finset.Icc l u, c.workTapes i y = none

private theorem covered_initial (M : MultiTapePTM k Bool Q) :
    covered (M.initialConfig w).tapes (fun _ => ∅) 0 := by
  intro i
  refine ⟨0, 0, ?_, by omega, le_rfl, le_rfl, by omega, fun _ _ => rfl⟩
  ext y
  change y ∈ insert (0 : ℤ) ∅ ↔ y ∈ Finset.Icc 0 0
  simp

private theorem covered_mono {c : Cfg k Bool Q w} {V : Fin k → Finset ℤ}
    {t t' : ℕ} (h : covered c V t) (ht : t ≤ t') : covered c V t' := by
  intro i
  obtain ⟨l, u, hv, hl, hl0, hu0, hu, hb⟩ := h i
  exact ⟨l, u, hv, by omega, hl0, hu0, by omega, hb⟩

private theorem covered_action {c : Cfg k Bool Q w} {V : Fin k → Finset ℤ} {t : ℕ}
    (h : covered c V t) (a : Turing.Action k Bool Q) :
    covered (a.apply c) (fun i => insert (c.workTapePos i) (V i)) (t + 1) := by
  intro i
  obtain ⟨l, u, hv, hl, hl0, hu0, hu, hblank⟩ := h i
  let old := c.workTapePos i
  let next := (a.apply c).workTapePos i
  have hold : l ≤ old ∧ old ≤ u := by
    apply Finset.mem_Icc.mp
    rw [← hv]
    exact Finset.mem_insert_self _ _
  have hmove : old - 1 ≤ next ∧ next ≤ old + 1 := by
    dsimp only [old, next, Action.apply]
    cases (a.workTapes i).2 <;> simp [SignType.cast]
    omega
  refine ⟨min l next, max u next, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change insert next (insert (c.workTapePos i) (V i)) = Finset.Icc (min l next) (max u next)
    rw [hv]
    ext y
    simp only [Finset.mem_insert, Finset.mem_Icc]
    change y = next ∨ l ≤ y ∧ y ≤ u ↔ min l next ≤ y ∧ y ≤ max u next
    omega
  · omega
  · omega
  · omega
  · omega
  · intro y hy
    have hy' : y ∉ Finset.Icc l u := by
      simp only [Finset.mem_Icc] at hy ⊢
      omega
    have hyold : y ≠ old := by
      intro h'
      exact hy' (h' ▸ Finset.mem_Icc.mpr hold)
    simp only [Action.apply]
    cases hw : (a.workTapes i).1 with
    | none => exact hblank y hy'
    | some s => exact (Function.update_of_ne hyold s _).trans (hblank y hy')

private theorem shadowed_replay (M : MultiTapePTM k Bool Q) (coins : List Bool) :
    let c := M.runClosedConfigFromCoins coins (M.initialConfig w)
    let s := (shadowed M).runClosedConfigFromCoins coins
      ((shadowed M).withCoin false |>.step ((shadowed M).initialConfig w))
    ∃ V, s.tapes = Shadow.cfg false true c.tapes V ∧ covered c.tapes V coins.length := by
  induction coins using List.reverseRecOn with
  | nil => exact ⟨fun _ => ∅, step_shadowed_initial M false, covered_initial M⟩
  | append_singleton coins bit ih =>
    let c := M.runClosedConfigFromCoins coins (M.initialConfig w)
    let s := (shadowed M).runClosedConfigFromCoins coins
      ((shadowed M).withCoin false |>.step ((shadowed M).initialConfig w))
    obtain ⟨V, hV, hc⟩ := ih
    simp only [replay_append, List.length_append, List.length_singleton]
    change ∃ V', (((shadowed M).withCoin bit).step s).tapes =
      Shadow.cfg false true (((M.withCoin bit).step c).tapes) V' ∧
      covered (((M.withCoin bit).step c).tapes) V' (coins.length + 1)
    cases hq : c.tapes.state with
    | none =>
      refine ⟨V, step_shadowed_halted M bit c s V hV hq, ?_⟩
      simpa only [MultiTapeMachine.step, hq] using covered_mono hc (Nat.le_succ coins.length)
    | some q =>
      refine ⟨(fun i => insert (c.tapes.workTapePos i) (V i)),
        step_shadowed_live M bit c s V hV hq, ?_⟩
      rw [step_toTM, step_of_state hq]
      exact covered_action hc _

private noncomputable def clearWork (k : ℕ) :
    MultiTapeTM (k + k) Bool (ClearListState (List.finRange k).length) :=
  clearList false true (List.finRange k)

private noncomputable def rewind (k : ℕ) : MultiTapeTM (k + k) Bool RewindState :=
  (MultiTapeTM.rewindInput Bool).extendTapes (noTapes (k + k))

private noncomputable def cleanup (k : ℕ) :
    MultiTapeTM (k + k) Bool (ClearListState (List.finRange k).length ⊕ RewindState) :=
  (clearWork k).seq (rewind k)

private def cleanupTime (k t len : ℕ) : ℕ := k * (5 * t + 5) + 1 + (len + 2)

private theorem run_clearWork {c : Cfg k Bool Q w} {V : Fin k → Finset ℤ} {t : ℕ}
    (hc : covered c V t) :
    (clearWork k).runFrom ((Shadow.cfg false true c V).withState (some (clearWork k).q₀))
      (k * (5 * t + 5) + 1) = ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩ := by
  classical
  choose L U hBounds using hc
  let a : Fin k → ℕ := fun i => (-(L i)).toNat
  let b : Fin k → ℕ := fun i => (U i).toNat
  let p : Fin k → ℕ := fun i => (c.workTapePos i - L i).toNat
  have hpos (i : Fin k) : L i ≤ c.workTapePos i ∧ c.workTapePos i ≤ U i := by
    apply Finset.mem_Icc.mp
    rw [← (hBounds i).1]
    exact Finset.mem_insert_self _ _
  have hA (i : Fin k) : (a i : ℤ) = -(L i) := by
    exact Int.toNat_of_nonneg (neg_nonneg.mpr (hBounds i).2.2.1)
  have hB (i : Fin k) : (b i : ℤ) = U i := by
    exact Int.toNat_of_nonneg (hBounds i).2.2.2.1
  have hP (i : Fin k) : (p i : ℤ) = c.workTapePos i - L i := by
    exact Int.toNat_of_nonneg (sub_nonneg.mpr (hpos i).1)
  have hready (i : Fin k) :
      PairReady false true (Shadow.cfg false true c V) i (a i) (b i) (p i) (V i) := by
    have heq : (p i : ℤ) - (a i : ℤ) = c.workTapePos i := by rw [hP, hA]; omega
    have hInt : Finset.Icc (-(a i : ℤ)) (b i) = Finset.Icc (L i) (U i) := by
      rw [hA, hB, neg_neg]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [Shadow.cfg, Fin.append_left, heq]
    · simp only [Shadow.cfg, Fin.append_right, heq]
    · rw [heq, hInt]
      exact (hBounds i).1
    · simp only [Shadow.cfg, Fin.append_right]
    · intro y hy
      rw [hInt] at hy
      simpa only [Shadow.cfg, Fin.append_left] using (hBounds i).2.2.2.2.2 y hy
  obtain ⟨path, hhead, hlast, htime⟩ :=
    exists_runPath_clearList (m₀ := false) (m₁ := true) Bool.false_ne_true (List.finRange k)
      (List.nodup_finRange k) a b p V (Shadow.cfg false true c V) (fun i _ => hready i)
  have hcleared : (clearedCfg (σ' := ClearListState (List.finRange k).length) (List.finRange k)
      (Shadow.cfg false true c V)) =
      (⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩ :
        Cfg (k + k) Bool (ClearListState (List.finRange k).length) w) := by
    simp [clearedCfg, Shadow.cfg]
  rw [hcleared] at hlast
  have hall : ∀ i : Fin k, a i + 2 * b i + p i + 5 ≤ 5 * t + 5 := by
    intro i
    obtain ⟨_, hl, _, _, hu, _⟩ := hBounds i
    have hl' := (hpos i).2
    have ha := hA i
    have hb := hB i
    have hp := hP i
    omega
  have hsum : ((List.finRange k).map fun i => a i + 2 * b i + p i + 5).sum ≤
      k * (5 * t + 5) := by
    rw [← Fin.sum_univ_def]
    calc
      _ ≤ ∑ _ : Fin k, (5 * t + 5) := Finset.sum_le_sum fun i _ => hall i
      _ = _ := by simp
  have hhalt : path.last.Halted := by rw [hlast]
  have hresult := runFrom_eq_of_runPath hhalt (htime.trans (Nat.add_le_add_right hsum 1))
  rw [hhead, hlast] at hresult
  exact hresult

private theorem run_rewind (c : Cfg (k + k) Bool RewindState w)
    (hc : c.state = some (rewind k).q₀) :
    (rewind k).runFrom c (w.length + 2) =
      ⟨none, 1, c.workTapes, c.workTapePos, c.output⟩ := by
  have hrun : (rewind k).runFrom c (c.inputPos.val - 1 + 2) =
      ⟨none, 1, c.workTapes, c.workTapePos, c.output⟩ := by
    rw [rewind, runFrom_noTapes]
    have heq : noTapesCfg c = ⟨some (MultiTapeTM.rewindInput Bool).q₀, c.inputPos,
        Fin.elim0, Fin.elim0, c.output⟩ := by
      refine Cfg.ext hc rfl ?_ ?_ rfl
      all_goals exact Subsingleton.elim _ _
    rw [heq, MultiTapeTM.runFrom_rewindInput]
  have hbound : c.inputPos.val - 1 + 2 ≤ w.length + 2 := by
    have := c.inputPos.isLt
    omega
  have hh : ((rewind k).runFrom c (c.inputPos.val - 1 + 2)).Halted := by rw [hrun]
  rw [runFrom_eq_of_halt (rewind k) _ hbound hh]
  exact hrun

private theorem run_cleanup {c : Cfg k Bool Q w} {V : Fin k → Finset ℤ} {t : ℕ}
    (hc : covered c V t) :
    (cleanup k).runFrom ((Shadow.cfg false true c V).withState (some (cleanup k).q₀))
      (cleanupTime k t w.length) = wordsCfg w none (fun _ => []) c.output := by
  have hclear := run_clearWork hc
  let mid : Cfg (k + k) Bool (ClearListState (List.finRange k).length) w :=
    ⟨none, c.inputPos, fun _ _ => none, fun _ => 0, c.output⟩
  have hr := run_rewind (mid.withState (some (rewind k).q₀)) rfl
  have hseq := MultiTapeTM.runFrom_seq (tm₀ := clearWork k) (tm₁ := rewind k)
    hclear (by rfl) hr (by rfl)
  simpa only [cleanup, cleanupTime, wordsCfg, mid, MultiTapeTM.seq, MultiTapeTM.combine, q₀_ofTr,
    Cfg.mapState, Cfg.withState, handOver, tapeOfList_nil, Option.map_none, Option.elim] using hseq

private theorem closed_config_ext {l : ℕ} {S : Type}
    {a b : Config l Bool S Empty w} (h : a.tapes = b.tapes) : a = b := by
  rcases a with ⟨ta, ca⟩
  rcases b with ⟨tb, cb⟩
  change ta = tb at h
  subst tb
  have hchannels : ca = cb := funext fun op => op.elim
  subst cb
  rfl

private theorem eval_shadowed (M : MultiTapePTM k Bool Q) (t : ℕ) :
    ProbComp.eval ((shadowed M).runClosedConfigFrom (t + 1) ((shadowed M).initialConfig w)) =
      (BitString.uniformList t).map (fun coins => (shadowed M).runClosedConfigFromCoins coins
        (((shadowed M).withCoin false).step ((shadowed M).initialConfig w))) := by
  have hmark (bit : Bool) :
      ((shadowed M).withCoin bit).step ((shadowed M).initialConfig w) =
        ((shadowed M).withCoin false).step ((shadowed M).initialConfig w) :=
    closed_config_ext ((step_shadowed_initial M bit).trans (step_shadowed_initial M false).symm)
  rw [eval_runClosedConfigFrom_eq_map_coins, BitString.uniformList_succ, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, runClosedConfigFromCoins, List.foldl_cons, hmark,
    PMF.bind_const]

private noncomputable def tidyTest (M : MultiTapePTM k Bool Q) :
    MultiTapePTM (k + k) Bool (Option Q ⊕ (ClearListState (List.finRange k).length ⊕ RewindState)) :=
  (shadowed M).seq (ofDeterministic (cleanup k))

private theorem eval_tidyTest_tapes (M : MultiTapePTM k Bool Q) (t : ℕ)
    (hhalt : ∀ z ∈ (ProbComp.eval (M.runClosedConfigFrom t (M.initialConfig w))).support,
      z.tapes.state = none) :
    (ProbComp.eval ((tidyTest M).runClosedConfigFrom (t + 1 + cleanupTime k t w.length)
        ((tidyTest M).initialConfig w))).map (fun z => z.tapes) =
      (ProbComp.eval (M.runClosed t w)).map (fun output => wordsCfg w none (fun _ => []) output) := by
  let S := shadowed M
  let C := ofDeterministic (Oracle := Empty) (cleanup k)
  let p := ProbComp.eval (S.runClosedConfigFrom (t + 1) (S.initialConfig w))
  have hclean (z : Config (k + k) Bool (Option Q) Empty w) (hz : z ∈ p.support) :
      z.tapes.state = none ∧
      (cleanup k).runFrom (MultiTapeMachine.Sequential.start C z).tapes (cleanupTime k t w.length) =
        wordsCfg w none (fun _ => []) z.tapes.output := by
    change z ∈ (ProbComp.eval ((shadowed M).runClosedConfigFrom (t + 1)
      ((shadowed M).initialConfig w))).support at hz
    rw [eval_shadowed] at hz
    obtain ⟨coins, hcoins, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    have ht := BitString.mem_support_uniformList_iff.mp hcoins
    have hm := M.runClosedConfigFromCoins_mem_support coins (M.initialConfig w)
    rw [ht] at hm
    obtain ⟨V, hV, hc⟩ := shadowed_replay (w := w) M coins
    rw [ht] at hc
    change _ = _ at hV
    constructor
    · rw [hV]
      simp only [Shadow.cfg, hhalt _ hm, Option.map_none]
    · simp only [MultiTapeMachine.Sequential.start, C, Turing.MultiTapePTM.ofDeterministic]
      rw [hV]
      exact run_cleanup hc
  have law :=
    eval_runClosedConfigFrom_seq S C (S.initialConfig w) (t + 1) (cleanupTime k t w.length)
      (fun z hz => (hclean z hz).1) (fun z hz final hfinal => by
        dsimp only [C] at hfinal
        rw [eval_runClosedConfigFrom_ofDeterministic, PMF.mem_support_pure_iff] at hfinal
        rw [hfinal]
        exact congrArg Cfg.state (hclean z hz).2)
  have hinit : (tidyTest M).initialConfig w =
      MultiTapeMachine.Sequential.left C (S.initialConfig w) := by
    apply closed_config_ext
    rfl
  rw [hinit, show tidyTest M = S.seq C from rfl, law]
  simp only [PMF.monad_bind_eq_bind, PMF.map_bind, C, eval_runClosedConfigFrom_ofDeterministic, PMF.pure_map]
  calc
    _ = p.map (fun z => wordsCfg w none (fun _ => []) z.tapes.output) := by
      change p.bind _ = p.bind _
      apply PMF.bind_congr_on_support
      intro z hz
      have h := (hclean z hz).2
      change PMF.pure (Cfg.mapState (Option.map Sum.inr) _) = _
      rw [h]
      rfl
    _ = _ := by
      change (ProbComp.eval ((shadowed M).runClosedConfigFrom (t + 1)
        ((shadowed M).initialConfig w))).map _ = _
      rw [eval_shadowed, eval_runClosed_eq_map_coins]
      simp only [PMF.map_comp, Function.comp_def]
      apply PMF.map_congr_on_support
      intro coins _
      obtain ⟨V, hV, _⟩ := shadowed_replay (w := w) M coins
      change _ = _ at hV
      rw [hV]
      rfl

private theorem tidyTest_computesTidily (M : MultiTapePTM k Bool Q) (t : ℕ)
    (hhalt : ∀ z ∈ (ProbComp.eval (M.runClosedConfigFrom t (M.initialConfig w))).support,
      z.tapes.state = none) :
    (tidyTest M).ComputesTidily w (t + 1 + cleanupTime k t w.length)
      (ProbOracleComp.sample (M.runClosed t w)) := by
  apply computesTidily_iff_nil_output.mpr
  intro State oracle s cfg hcfg _
  have heq : cfg = (tidyTest M).initialConfig w :=
    closed_config_ext (hcfg.trans (Cfg.init_eq_wordsCfg _ _).symm)
  subst cfg
  refine ⟨?_, fun _ _ op => op.elim⟩
  have heval := congrArg (PMF.map (fun c => (c, s))) (eval_tidyTest_tapes M t hhalt)
  simpa only [runOracleConfigFrom_empty, ProbOracleComp.runWith_sample, PMF.map_comp,
    Function.comp_def, List.nil_append, id_eq] using heval

/-- An invocation of a fixed advised test can restore the input head and clear its work tapes
with a linear overhead. The coefficient depends on the fixed machine. -/
theorem exists_computesTidily_adv_test (A : AdvisedTest) :
    ∃ c : ℕ, Turing.MultiTapePTM.Internal.Oracle.ComputesTidilyInTimeOn (Operation := Empty)
      encAdvisedInput encBool (fun u => c * (A.time u + (encAdvisedInput u).length + 1))
      (fun u => ProbOracleComp.sample (A.run u)) := by
  obtain ⟨k, Q, _, M, hM⟩ := A.realized
  refine ⟨5 * k + 5, inferInstance, _, _, inferInstance, tidyTest M, fun u => ?_⟩
  obtain ⟨hout, hhalt⟩ := hM u
  have htime : A.time u + 1 + cleanupTime k (A.time u) (encAdvisedInput u).length ≤
      (5 * k + 5) * (A.time u + (encAdvisedInput u).length + 1) := by
    unfold cleanupTime
    nlinarith only [Nat.zero_le (k * (encAdvisedInput u).length), Nat.zero_le (A.time u),
      Nat.zero_le (encAdvisedInput u).length]
  refine ((tidyTest_computesTidily M (A.time u) hhalt).mono htime).congr fun State oracle s => ?_
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_sample, PMF.map_comp]
  rw [← hout, PMF.map_comp]
  rfl

end LevelledHE.Lib.AmpSizeAlt

end
