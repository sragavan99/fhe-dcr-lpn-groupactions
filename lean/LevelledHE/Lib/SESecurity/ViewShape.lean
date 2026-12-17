module

public import LevelledHE.Lib.SESecurity.ChainLaw
public import LevelledHE.Lib.SESecurity.RangeLaws
public import LevelledHE.Lib.SECycle.ExactView
public import LevelledHE.Statements.lem_se_chain
import CslibFrontier.Foundations.Data.List.Counting

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE

/-- The actual view is clear, dummy, or strictly in the ordinary format. -/
inductive LevelledViewShape (lam L : ℕ) (b : Bool) : LevelledView → Prop where
  | clear (ht : ¬ SE.SetupTests lam) : LevelledViewShape lam L b ([], [], [b])
  | dummy (ht : SE.SetupTests lam) :
      LevelledViewShape lam L b ([false], [false], List.replicate (8 * (SE.params lam).t) false)
  | ordinary (ht : SE.SetupTests lam) (pk evk ct : List Bool)
      (hflag : pk.headD false = true)
      (hpk : pk.length = 1 + 12 * (SE.params lam).t)
      (hevk : evk.length = evalKeyWidth (SE.params lam) L)
      (hct : ct.length = 8 * (SE.params lam).t) : LevelledViewShape lam L b (pk, evk, ct)

private theorem length_evalKeyWord_of_fields (p : SE.SchemeParams) (L N g : ℕ)
    (powers : List ℕ) (rows : List (List SE.Pair))
    (hp : powers.length = p.M L) (hr : rows.length = p.M L - 1)
    (hlen : ∀ row ∈ rows, row.length = p.J) :
    (evalKeyWord p.t ⟨L, N, g, powers, rows⟩).length = evalKeyWidth p L := by
  have hpw : (powers.flatMap (writeBits (4 * p.t))).length = powers.length * (4 * p.t) :=
    List.length_flatMap_of_forall_length_eq (fun _ _ => Sanity.Levelled.length_writeBits _ _)
  have hrows : rows.flatten.length = rows.length * p.J := by
    rw [← List.flatMap_id]
    exact List.length_flatMap_of_forall_length_eq (fun x hx => hlen x hx)
  simp only [evalKeyWord, evalKeyWidth, List.length_append, List.length_singleton,
    List.length_replicate, Sanity.Levelled.length_writeBits, hpw, SECycle.length_tableWord,
    hrows, hp, hr, Nat.mul_comm (p.M L) (4 * p.t), Nat.mul_assoc (8 * p.t)]
  omega

theorem assembleChainView_shape (lam L N g : ℕ) (b : Bool) (ht : SE.SetupTests lam)
    (powers : List ℕ) (pairs : List SE.Pair)
    (hp : powers.length = (SE.params lam).M L) (hs : pairs.length = (SE.params lam).U L) :
    LevelledViewShape lam L b (assembleChainView (SE.params lam) L N g powers pairs) := by
  let p := SE.params lam
  let rows := (List.range (p.M L - 1)).map fun k => (pairs.drop (1 + k * p.J)).take p.J
  have hRows : rows.length = p.M L - 1 := by simp only [rows, List.length_map, List.length_range]
  have hlen (row : List SE.Pair) (hr : row ∈ rows) : row.length = p.J := by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
    simp only [List.length_take, List.length_drop]
    apply min_eq_left
    have hk' := Nat.mul_le_mul_right p.J (Nat.succ_le_of_lt (List.mem_range.mp hk))
    rw [Nat.succ_mul] at hk'
    change pairs.length = 1 + (p.M L - 1) * p.J at hs
    omega
  refine .ordinary ht _ _ _ (by rfl) ?_ ?_ (SECycle.length_pairWord _ _)
  · change (true :: publicResiduesWord p.t _).length = _
    rw [List.length_cons, SECycle.length_publicResiduesWord, Nat.add_comm]
  · exact length_evalKeyWord_of_fields p L N g powers rows hp hRows hlen

private theorem shape_of_mem_sampleChain (lam L N g : ℕ) (b : Bool) (ht : SE.SetupTests lam)
    (cut : ℕ) (exponent : PMF ℕ) (below : ℕ → PMF ℕ) {view : LevelledView}
    (hv : view ∈ (sampleChain (SE.params lam) L cut b (SE.dictionaryList
      (SE.params lam).toTransitionParams) N g exponent below).support) :
    LevelledViewShape lam L b view := by
  let p := SE.params lam
  simp only [sampleChain, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨exponents, he, pairs, hpairs, hv⟩ := hv
  have hE := SECycle.length_of_mem_mapM _ _ he
  have hP := SECycle.length_of_mem_mapM _ _ hpairs
  subst view
  apply assembleChainView_shape lam L N g b ht
  · simpa only [List.length_map, List.length_range] using hE
  · simpa only [List.length_zipIdx, length_chainPositions, SE.SchemeParams.U] using hP

/-- The actual view support has the specified field shape in all three branches. -/
theorem shape_of_mem_levelledView (hChain : LevelledHE.Statements.lem_se_chain)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool) {view : LevelledView}
    (hv : view ∈ (ProbComp.eval (levelledView P lam L b)).support) :
    LevelledViewShape lam L b view := by
  by_cases ht : SE.SetupTests lam
  · rw [(hChain P lam L b ht).2.2.2.1, chainViewAt, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hv
    obtain ⟨setup, -, hv⟩ := hv
    cases setup with
    | none =>
      simp only [chainViewFromSetup, SE.DrawComp.run, cappedRun, OracleComp.interpret_pure,
        ProbComp.eval_pure, PMF.mem_support_pure_iff, LevelledKeys.dummy] at hv
      exact hv ▸ .dummy ht
    | some pair =>
      obtain ⟨N, g⟩ := pair
      rw [chainViewFromSetup, SE.DrawComp.run, Lib.Samplers.eval_cappedRun, evalWith_sampleChain] at hv
      exact shape_of_mem_sampleChain lam L N g b ht _ _ _ hv
  · have htest : paramsTestsPass lam = false := decide_eq_false ht
    simp only [SE.levelledView, SE.keyGen, htest, Bool.false_eq_true, ite_false, pure_bind,
      levelledViewFromKeys, freshEnc, map_pure, LevelledKeys.clear, SE.DrawComp.run, cappedRun,
      OracleComp.interpret_pure, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hv
    exact hv ▸ .clear ht

private theorem width_dummy_le (p : SE.SchemeParams) (L : ℕ) : 2 + 8 * p.t ≤ levelledViewWidth p L := by
  unfold levelledViewWidth evalKeyWidth
  omega

theorem length_encLevelledView_of_shape {lam L : ℕ} {b : Bool} {view : LevelledView}
    (hv : LevelledViewShape lam L b view) :
    let width := if paramsTestsPass lam then levelledViewWidth (SE.params lam) L else 1
    (encLevelledView width view).length = width := by
  cases hv with
  | clear ht =>
    have htest : paramsTestsPass lam = false := decide_eq_false ht
    simp [encLevelledView, htest]
  | dummy ht =>
    have htest : paramsTestsPass lam = true := decide_eq_true ht
    have hw := width_dummy_le (SE.params lam) L
    simp only [encLevelledView, htest, ite_true, List.length_append,
      List.length_singleton, List.length_replicate]
    omega
  | ordinary ht pk evk ct hflag hpk he hct =>
    have htest : paramsTestsPass lam = true := decide_eq_true ht
    simp only [encLevelledView, htest, ite_true, List.length_append,
      List.length_replicate, hpk, he, hct, levelledViewWidth, Nat.sub_self, Nat.add_zero]

theorem length_of_mem_levelledViewLaw (hChain : LevelledHE.Statements.lem_se_chain)
    (P : PrimeSampler) (lam L : ℕ) (b : Bool) {word : List Bool}
    (hw : word ∈ (levelledViewLaw P lam L b).support) :
    word.length = if paramsTestsPass lam then levelledViewWidth (SE.params lam) L else 1 := by
  rw [levelledViewLaw, PMF.mem_support_map_iff] at hw
  obtain ⟨view, hv, rfl⟩ := hw
  exact length_encLevelledView_of_shape (shape_of_mem_levelledView hChain P lam L b hv)

end LevelledHE.Lib.SESecurity

end
