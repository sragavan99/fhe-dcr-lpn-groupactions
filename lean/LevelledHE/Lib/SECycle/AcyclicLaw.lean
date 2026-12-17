module

public import LevelledHE.Lib.SECycle.ShiftCircuit
public import LevelledHE.Lib.SECycle.Advice
public import LevelledHE.Lib.SESecurity.Advantage
public import LevelledHE.Lib.SESecurity.Threshold
public import LevelledHE.Lib.SEInfra.Interpreter
public import LevelledHE.Lib.SEParams.Canonical
import CslibFrontier.Computability.Circuit.Boolean.Substitution

@[expose] public section

namespace LevelledHE.Lib.SECycle

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

theorem keyCycleGame_project_defined (P : SE.PrimeSampler) (lam : ℕ)
    (h : SE.KeyCycleDefined P lam) :
    let p := SE.params lam
    (SE.keyCycleGame P lam false).map (SE.keyCycleProjection p.t p.J) = SE.seddhReal P SE.seT p.ell ∧
    (SE.keyCycleGame P lam true).map (SE.keyCycleProjection p.t p.J) = SE.seddhRandom P SE.seT p.ell := by
  have hfalse := keyCycleGame_project P lam h false
  have htrue := keyCycleGame_project P lam h true
  simp only [SE.tableFreeDDHGame, ite_eq_left h, Bool.false_eq_true, ite_false, ite_true] at hfalse htrue
  exact ⟨hfalse, htrue⟩

private def projectWord (t : ℕ) (word : List Bool) : List Bool :=
  word.take (12 * t) ++ word.drop (word.length - 8 * t)

private theorem projectWord_polyTime :
    ComputableInPolyTime (fun a : ℕ × List Bool => projectWord a.1 a.2)
      (encProd encUnary encBits) encBits := by
  unfold projectWord
  polytime

private theorem keyCycleGame_map_projectWord (P : SE.PrimeSampler) (lam : ℕ) (z : Bool) :
    (SE.keyCycleGame P lam z).map (projectWord (SE.params lam).t) = SE.tableFreeDDHGame P lam z := by
  let p := SE.params lam
  by_cases h : SE.KeyCycleDefined P lam
  · rw [← keyCycleGame_project P lam h z]
    apply PMF.map_congr_on_support
    intro word hw
    have hlen : word.length = SE.keyCycleViewWidth p.t p.J :=
      length_of_mem_keyCycleGameWith (P := P) (lam := lam) (π := p.toTransitionParams) h.1 h.2 hw
    change projectWord p.t word = SE.keyCycleProjection p.t p.J word
    unfold projectWord SE.keyCycleProjection
    rw [hlen, SE.keyCycleViewWidth]
    congr 2
    omega
  · rw [SE.tableFreeDDHGame, ite_eq_right h]
    have hoff : SE.keyCycleGame P lam z = PMF.pure [] :=
      keyCycleGameWith_off_domain (P := P) (lam := lam) (π := p.toTransitionParams) h _
    rw [hoff, PMF.pure_map]
    simp only [projectWord, List.take_nil, List.drop_nil, List.nil_append]

theorem tableFreeDDH_of_keyCycleAssumption (P : SE.PrimeSampler) (h : SE.KeyCycleAssumption P) :
    NonuniformlyIndistinguishable (fun lam => SE.tableFreeDDHGame P lam false)
      (fun lam => SE.tableFreeDDHGame P lam true) := by
  have h' := Lib.FHE.nonuniformlyIndistinguishable_map_with_parameter h
    polynomiallyBounded_params_t projectWord_polyTime
  simpa only [keyCycleGame_map_projectWord] using h'

/-- The marked bound is read using a single interpreter fixed before its exponent cutoff. -/
theorem seddh_cycleCircuitTest_le {D : AdvisedTest}
    (hD : ∀ (ell n R : ℕ) (C : Circuit Boolean.signature n 1), 2 ^ 12 ≤ R →
      1 + ell + n + C.size ≤ 2 * R ^ 40 →
      ∃ advice : List Bool, D.SizeAtMostOn ell advice {word | word.length = n} (R ^ 128 : ℕ) ∧
        ∀ word, word.length = n →
          ProbComp.eval (D.atSize ell advice word) = ProbComp.eval (SE.cycleCircuitTest C word))
    {P : SE.PrimeSampler} {ε : ℝ} {ell₀ lam R : ℕ}
    (hBound : SE.SEDDHBoundFrom P SE.seT ε D ell₀) (hp : SE.KeyCycleDefined P lam)
    (hcut : ell₀ ≤ (SE.params lam).ell) (hR : 2 ^ 12 ≤ R)
    (hbudget : ((R ^ 128 : ℕ) : ℝ) ≤ 2 ^ SE.seddhExponent ε (SE.params lam).ell)
    (C : Circuit Boolean.signature (20 * (SE.params lam).t) 1)
    (hsize : 1 + (SE.params lam).ell + 20 * (SE.params lam).t + C.size ≤ 2 * R ^ 40) :
    (SE.wordAdvantage (SE.seddhReal P SE.seT (SE.params lam).ell)
      (SE.seddhRandom P SE.seT (SE.params lam).ell) (SE.cycleCircuitTest C) : ℝ) ≤
        2 ^ (-SE.seddhExponent ε (SE.params lam).ell) := by
  let p := SE.params lam
  let X := SE.seddhReal P SE.seT p.ell
  let Y := SE.seddhRandom P SE.seT p.ell
  have ht : SE.seT p.ell = p.t := params_seT_of_tests hp.1
  have hell : 1 ≤ p.ell := (Lib.SEParams.ell_pos_arity_atV (v := p.v) (params_v_pos lam)).1
  obtain ⟨advice, ha, he⟩ := hD p.ell (20 * p.t) R C hR hsize
  have hw (word : List Bool) (hword : word ∈ X.support ∪ Y.support) : word.length = 20 * p.t := by
    rw [← ht]
    exact Lib.SESecurity.length_of_mem_seddhSupport hword
  have hb : D.SizeAtMostOn p.ell advice (X.support ∪ Y.support)
      ((2 : ℝ) ^ SE.seddhExponent ε p.ell) :=
    ⟨ha.1.trans hbudget, fun word hword => (ha.2 word (hw word hword)).trans hbudget⟩
  have hEq : SE.wordAdvantage X Y (D.atSize p.ell advice) = SE.wordAdvantage X Y (SE.cycleCircuitTest C) :=
    wordAdvantage_congr fun word hword => he word (hw word hword)
  change (SE.wordAdvantage X Y (SE.cycleCircuitTest C) : ℝ) ≤ _
  rw [← hEq]
  exact (hBound p.ell hcut).2 hell advice hb

theorem negligible_markedDDH_error {ε : ℝ} (hε : 2 / 3 < ε) (hε' : ε < 1) :
    Negligible (fun lam => Real.toNNReal ((2 : ℝ) ^ (-SE.seddhExponent ε (SE.params lam).ell))) := by
  apply negligible_of_eventually_le (Lib.SESecurity.negligible_exponential_residual lem_se_instance hε hε')
  apply Filter.Eventually.of_forall
  intro lam
  have heta : 0 ≤ SE.seddhExponent ε (SE.params lam).ell := by
    unfold SE.seddhExponent
    positivity
  apply Real.toNNReal_mono
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- The encoded exact table-free bit law, before the public-key flag is attached. -/
noncomputable def acyclicExactBitLaw (P : SE.PrimeSampler) (t ell : ℕ) (b : Bool) : PMF (List Bool) :=
  (SE.seddhSetup P (fun _ => t) ell).bind fun (N, g, x) =>
    (SE.keyCycleCpaChallenge b N g x).map fun c =>
      SE.encSEDDHInput t (N, g, SE.publicPower N g x, c.1, c.2)

private theorem encSEDDHInput_as_cycleWord (t N g h : ℕ) (c : SE.Pair) :
    SE.encSEDDHInput t (N, g, h, c.1, c.2) = SE.encKeyCycleView t ⟨⟨N, g, h⟩, [], c⟩ := by
  simp only [SE.encSEDDHInput, SE.encKeyCycleView, SE.publicResiduesWord, SE.pairWord,
    List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem seddh_encoded_pair_law (P : SE.PrimeSampler) (tOf : ℕ → ℕ) (ell : ℕ) (z : Bool) :
    (if z then SE.seddhRandom P tOf ell else SE.seddhReal P tOf ell) =
      (SE.seddhSetup P tOf ell).bind fun (N, g, x) =>
        (SE.keyCycleChallenge z N g x).map fun c =>
          SE.encSEDDHInput (tOf ell) (N, g, SE.publicPower N g x, c.1, c.2) := by
  cases z <;> rfl

theorem seddh_encoded_field_bounds {P : SE.PrimeSampler} {tOf : ℕ → ℕ} {ell : ℕ}
    (ht : tOf ell ∈ P.lengths) {word : List Bool}
    (hw : word ∈ (SE.seddhReal P tOf ell).support ∪ (SE.seddhRandom P tOf ell).support) :
    let t := tOf ell
    let N := natOfBits (word.take (4 * t))
    let B := natOfBits (word.drop (word.length - 4 * t))
    1 < N ∧ N < 2 ^ (4 * t) ∧ B < 2 ^ (4 * t) ∧ B < N ^ 2 := by
  have hword : ∃ z : Bool, word ∈ (if z then SE.seddhRandom P tOf ell else SE.seddhReal P tOf ell).support :=
    hw.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
  obtain ⟨z, hz⟩ := hword
  rw [seddh_encoded_pair_law, PMF.mem_support_bind_iff] at hz
  obtain ⟨⟨N, g, x⟩, hdraw, hc⟩ := hz
  rw [PMF.mem_support_map_iff] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  have hmod := (seddhSetup_support ht hdraw).1
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
  have hN2 := modulus_squared_lt_word_bound hmod
  have hNw := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hN2
  have hB := keyCycleChallenge_high_support hN.pos g x z hc
  have hBw := hB.trans hN2
  rw [encSEDDHInput_as_cycleWord]
  have hc := keyCycleView_encoded_fields (tOf ell) ⟨⟨N, g, SE.publicPower N g x⟩, [], c⟩ hNw hBw
  dsimp only at hc ⊢
  rw [hc.1, hc.2]
  exact ⟨hN, hNw, hBw, hB⟩

theorem acyclicExactBitLaw_zero (P : SE.PrimeSampler) (t ell : ℕ) (ht : t ∈ P.lengths) :
    acyclicExactBitLaw P t ell false = SE.seddhReal P (fun _ => t) ell := by
  have hh := seddh_encoded_pair_law P (fun _ => t) ell false
  simp only [Bool.false_eq_true, ite_false] at hh
  rw [acyclicExactBitLaw, hh]
  apply PMF.bind_congr_on_support
  rintro ⟨N, g, x⟩ hdraw
  have hmod := (seddhSetup_support ht hdraw).1
  have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
  dsimp only
  rw [keyCycleCpaChallenge_zero hN.pos]

theorem acyclicExactBitLaw_map_shift (P : SE.PrimeSampler) (t ell : ℕ) (ht : t ∈ P.lengths)
    (z : Bool) :
    ((if z then SE.seddhRandom P (fun _ => t) ell else SE.seddhReal P (fun _ => t) ell)).map
      (SE.keyCycleShift t) = if z then SE.seddhRandom P (fun _ => t) ell else acyclicExactBitLaw P t ell true := by
  rw [seddh_encoded_pair_law, PMF.map_bind]
  have hR := seddh_encoded_pair_law P (fun _ => t) ell true
  simp only [ite_true] at hR
  rw [hR, acyclicExactBitLaw]
  cases z <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    apply PMF.bind_congr_on_support <;> rintro ⟨N, g, x⟩ hw
  all_goals
    have hmod := (seddhSetup_support ht hw).1
    have hN := (Lib.Paillier.one_lt_and_odd_of_isModulus (P.lengths_ge _ ht) hmod).1
    have hN2 := modulus_squared_lt_word_bound hmod
    have hNw := (Nat.le_self_pow (by decide : 2 ≠ 0) N).trans_lt hN2
    simp only [encSEDDHInput_as_cycleWord]
  · exact keyCycleChallenge_shift (g := g) (x := x) hN.pos hNw hN2.le [] false
  · exact keyCycleChallenge_shift (g := g) (x := x) hN.pos hNw hN2.le [] true

private def flagCircuit (n : ℕ) : Circuit Boolean.signature n (1 + n) :=
  (Circuit.oneGate (σ := Boolean.signature) (.const true) Fin.elim0).append (Circuit.id Boolean.signature n)

private theorem flagCircuit_eval {n : ℕ} (word : List Bool) :
    (flagCircuit n).eval Boolean.interpretation (BitString.ofList n word) =
      BitString.ofList (1 + n) (true :: word) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · simp only [flagCircuit, Circuit.eval_append, Fin.append_right, Circuit.id, Circuit.eval_wiring, Function.id_def, BitString.ofList,
      Fin.val_natAdd, Nat.one_add, List.getD_cons_succ]
    rfl

private theorem cycleCircuitTest_flag {n : ℕ} (A : Circuit Boolean.signature (1 + n) 1)
    (word : List Bool) :
    SE.cycleCircuitTest (A.comp (flagCircuit n)) word = SE.cycleCircuitTest A (true :: word) := by
  unfold SE.cycleCircuitTest
  rw [Circuit.eval_comp, flagCircuit_eval]

private theorem cycleCircuitTest_comp {n : ℕ} (A : Circuit Boolean.signature n 1)
    (C : Circuit Boolean.signature n n) (word out : List Bool)
    (hC : C.eval Boolean.interpretation (BitString.ofList n word) = BitString.ofList n out) :
    SE.cycleCircuitTest (A.comp C) word = SE.cycleCircuitTest A out := by
  unfold SE.cycleCircuitTest
  rw [Circuit.eval_comp, hC]

/-- The flagged pair of tests in the table-free concrete CPA reduction. -/
theorem acyclicShiftCircuits {P : SE.PrimeSampler} {lam : ℕ}
    (hp : SE.KeyCycleDefined P lam) (A : Circuit Boolean.signature (1 + 20 * (SE.params lam).t) 1) :
    let p := SE.params lam
    ∃ A₀ A₁ : Circuit Boolean.signature (20 * p.t) 1,
      A₀.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧ A₁.size ≤ A.size + SE.keyCycleShiftBudget p.t ∧
      ∀ word ∈ (SE.seddhReal P SE.seT p.ell).support ∪ (SE.seddhRandom P SE.seT p.ell).support,
        SE.cycleCircuitTest A₀ word = SE.cycleCircuitTest A (true :: word) ∧
        SE.cycleCircuitTest A₁ word = SE.cycleCircuitTest A (true :: SE.keyCycleShift p.t word) := by
  let p := SE.params lam
  let n := 20 * p.t
  have hT : SE.seT p.ell = p.t := params_seT_of_tests hp.1
  have ht : 0 < p.t := Nat.lt_of_lt_of_le (by decide : 0 < 64) hp.1.t_ge
  obtain ⟨C, hCs, hC⟩ := exists_keyCycleShiftCircuit p.t n ht (by dsimp only [n]; omega)
  let A₀ := A.comp (flagCircuit n)
  let A₁ := A₀.comp C
  have hflag : (flagCircuit n).size = 1 := rfl
  refine ⟨A₀, A₁, ?_, ?_, ?_⟩
  · change A₀.size ≤ A.size + SE.keyCycleShiftBudget p.t
    simp only [A₀, Circuit.size_comp, hflag]
    omega
  · change A₁.size ≤ A.size + SE.keyCycleShiftBudget p.t
    simp only [A₁, A₀, Circuit.size_comp, hflag]
    omega
  · intro word hw
    have hlen : word.length = n := by
      change word.length = 20 * p.t
      rw [← hT]
      exact Lib.SESecurity.length_of_mem_seddhSupport hw
    have ht' : SE.seT p.ell ∈ P.lengths := hT.symm ▸ hp.2
    have hf := seddh_encoded_field_bounds ht' hw
    have hf' : let N := natOfBits (word.take (4 * p.t)); let B := natOfBits (word.drop (n - 4 * p.t));
        1 < N ∧ N < 2 ^ (4 * p.t) ∧ B < 2 ^ (4 * p.t) ∧ B < N ^ 2 := by
      rw [← hlen, ← hT]
      exact hf
    obtain ⟨hN, hNw, hBw, hB⟩ := hf'
    have h0 : SE.cycleCircuitTest A₀ word = SE.cycleCircuitTest A (true :: word) :=
      cycleCircuitTest_flag (n := n) A word
    have h1 : SE.cycleCircuitTest A₁ word = SE.cycleCircuitTest A₀ (SE.keyCycleShift p.t word) :=
      cycleCircuitTest_comp A₀ C word (SE.keyCycleShift p.t word) (hC word hlen hN hNw hBw hB)
    have h2 : SE.cycleCircuitTest A₀ (SE.keyCycleShift p.t word) =
        SE.cycleCircuitTest A (true :: SE.keyCycleShift p.t word) :=
      cycleCircuitTest_flag (n := n) A (SE.keyCycleShift p.t word)
    exact ⟨h0, h1.trans h2⟩

end LevelledHE.Lib.SECycle

end
