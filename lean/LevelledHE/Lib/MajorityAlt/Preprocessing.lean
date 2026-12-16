module

public import LevelledHE.Lib.MajorityAlt.Sampling
public import LevelledHE.Lib.KDM.Cycle
public import LevelledHE.Lib.EfficiencyAlt.LaneMachineTidy
public import LevelledHE.Lib.TransitionAlt.DerivedBitTime
import LevelledHE.Lib.ReadMachineAlt.Timing
import LevelledHE.Lib.EfficiencyAlt.P1ParamTable
import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
public import LevelledHE.Lib.FHEParserAlt.ClosedEvkParser
import LevelledHE.Lib.FHEKeyGenAlt.ClosedKeyGenFormat
import LevelledHE.Lib.Efficiency.KeyGenLength
import LevelledHE.Lib.Main.FormatTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Tactic.EncLen

@[expose] public section

namespace LevelledHE.Lib.MajorityAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open EfficiencyAlt TransitionAlt Polynomial
open Efficiency (drawRun_bind drawRun_pure)

abbrev CycleRequest := ℕ × List Bool
abbrev encCycleRequest : CycleRequest ↪ List Bool := encProd encUnary encBits

/-- The union of CYC game supports at a passing setup. -/
def CycleRequestSupported (S : LevelledSetup) (a : CycleRequest) : Prop :=
  S.Tests a.1 ∧ a.2 ∈
    (keyCycleGame S.alpha S.theta S.delta' a.1 false).support ∪
      (keyCycleGame S.alpha S.theta S.delta' a.1 true).support

abbrev ParsedCycle := DerivedBitsInput × ℕ
private abbrev encParsedCycle : ParsedCycle ↪ List Bool := encProd encDerivedBitsInput encNat

def transitionOrDefault : ClosedEvaluationKey → TransitionData
  | .key d => d
  | .zero | .empty => default

private theorem transitionOrDefault_polyTime :
    ComputableInPolyTime transitionOrDefault FHEParserAlt.encClosedEvaluationKey encTransitionData := by
  have h := sumElim (encA := encUnit) (const (default : TransitionData))
    (sumElim (encA := encUnit) (const (default : TransitionData)) (id' (encIn := encTransitionData)))
  exact (h.comp FHEParserAlt.closedEvaluationKeyToSum_polyTime).of_enc_eq (fun key => by cases key <;> rfl)

noncomputable def decodeCycle (S : LevelledSetup) (a : CycleRequest) : ParsedCycle :=
  let width := 4 * (S.prm a.1).t
  let stop := a.2.length - width
  ((a.1, transitionOrDefault (FHE.closedEvkOfWord S a.1
      (writeBits width 1 ++ a.2.take stop))), natOfBits (a.2.drop stop))

private theorem decodeCycle_polyTime (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hadm : Statements.lem_admissible) :
    ComputableInPolyTime (decodeCycle S) encCycleRequest encParsedCycle := by
  let hl := fst encUnary encBits
  let hw := snd encUnary encBits
  have hwidth := unary_mul' (const 4) ((Efficiency.unary_t_at_lambda S htable).comp hl)
  have hstop := unary_sub' (length_bits.comp hw) hwidth
  have hprefix := bitsAppend (Main.writeBits_polyTime hwidth (const 1)) (bitsTakeWithInput hw hstop)
  have hparse := (FHEParserAlt.closedEvkOfWord_polyTime S htable hadm).comp (hl.prod hprefix)
  have hchallenge := Main.natOfBits_polyTime.comp (bitsDropWithInput hw hstop)
  exact (hl.prod (transitionOrDefault_polyTime.comp hparse)).prod hchallenge

private theorem decodeCycle_eq (S : LevelledSetup) (a : CycleRequest) (h : S.Tests a.1) :
    (decodeCycle S a).1.1 = a.1 ∧
      ((decodeCycle S a).1.2, (decodeCycle S a).2) = KDM.readCycleInput (S.tp a.1) a.2 := by
  have ht : 64 ≤ (S.prm a.1).t := h.t_ge
  have hwidth : 0 < 4 * (S.prm a.1).t := by omega
  have hone : 1 < 2 ^ (4 * (S.prm a.1).t) := Nat.one_lt_pow hwidth.ne' (by decide)
  classical
  simp only [decodeCycle, FHE.closedEvkOfWord, ite_eq_left h,
    List.take_left' (Sanity.Levelled.length_writeBits _ _),
    List.drop_left' (Sanity.Levelled.length_writeBits _ _), Sanity.Levelled.natOfBits_writeBits hone,
    Nat.one_ne_zero, ↓reduceIte, transitionOrDefault, KDM.readCycleInput]
  exact ⟨trivial, rfl⟩

private theorem wellFormed_of_mem_cycleInput (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    (S : LevelledSetup) {lam : ℕ} (ht : S.Tests lam)
    {b : Bool} {input : TransitionData × ℕ}
    (hin : input ∈ (KDM.cycleInputLaw (S.prm lam) b).support) :
    input.1.WellFormed (S.tp lam) := by
  obtain ⟨⟨d, data, f⟩, hd, hc⟩ := (PMF.mem_support_bind_iff _ _ _).mp hin
  obtain ⟨d', hmod, htrans⟩ := (PMF.mem_support_bind_iff _ _ _).mp hd
  obtain ⟨⟨data', f'⟩, hdf, he⟩ := (PMF.mem_support_map_iff _ _ _).mp htrans
  simp only [Prod.mk.injEq] at he
  obtain ⟨hd', ht', hf'⟩ := he
  subst d'
  subst data'
  subst f'
  obtain ⟨c, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  have hN := Lib.Security.isModulus_of_mem_dcrModulusLaw hs ht.t_ge hmod
  exact (KDM.cycleTransition_valid hs hp ha ht hN hdf).2.2.1

private theorem cycleRequestSupported_exists_encoding {S : LevelledSetup} {a : CycleRequest}
    (h : CycleRequestSupported S a) :
    ∃ b, ∃ input ∈ (KDM.cycleInputLaw (S.prm a.1) b).support,
      encClosedTransitionData (S.tp a.1) input.1 ++ writeBits (4 * (S.prm a.1).t) input.2 = a.2 := by
  obtain ⟨ht, hw⟩ := h
  have hb : ∃ b, a.2 ∈ (keyCycleGame S.alpha S.theta S.delta' a.1 b).support := by
    rcases hw with hw | hw
    · exact ⟨false, hw⟩
    · exact ⟨true, hw⟩
  obtain ⟨b, hb⟩ := hb
  rw [KDM.keyCycleGame_eq_map_cycleInput ht] at hb
  obtain ⟨input, hin, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hb
  exact ⟨b, input, hin, he⟩

private theorem decodeCycle_supported (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    (S : LevelledSetup) {a : CycleRequest} (h : CycleRequestSupported S a) :
    (decodeCycle S a).1 ∈ DerivedBitSupported S () := by
  obtain ⟨b, input, hin, he⟩ := cycleRequestSupported_exists_encoding h
  have he' := (decodeCycle_eq S a h.1).2
  have hread := KDM.readCycleInput_of_mem_cycleInput hs hp ha h.1 hin
  change KDM.readCycleInput (S.tp a.1)
    (encClosedTransitionData (S.tp a.1) input.1 ++ writeBits (4 * (S.prm a.1).t) input.2) = input at hread
  rw [← he, hread] at he'
  change S.Tests (decodeCycle S a).1.1 ∧ _
  have hkey : (decodeCycle S a).1.2 = input.1 := congrArg Prod.fst he'
  rw [(decodeCycle_eq S a h.1).1, hkey]
  exact ⟨h.1, wellFormed_of_mem_cycleInput hs hp ha S h.1 hin⟩

theorem cycleRequest_length_le (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    (S : LevelledSetup) (htable : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ∃ q : Polynomial ℕ, ∀ a, CycleRequestSupported S a → (encCycleRequest a).length ≤ q.eval a.1 := by
  obtain ⟨p, hp'⟩ := Efficiency.exists_polynomial_encTransitionData_wellFormed_length_le ha S
  obtain ⟨q, hq⟩ := (FHEKeyGenAlt.closedTransitionWord_polyTime S htable).polyBounded_length.exists_polynomial
  obtain ⟨c, d, hr⟩ := polynomiallyBounded_iff_le.mp (Efficiency.polynomiallyBounded_t S)
  refine ⟨C 2 * X + 1 + q.comp (C 2 * X + 1 + p) + C (4 * c) * (X + 1) ^ d, ?_⟩
  intro a ha'
  obtain ⟨b, input, hi, he⟩ := cycleRequestSupported_exists_encoding ha'
  have hform := wellFormed_of_mem_cycleInput hs hp ha S ha'.1 hi
  have hlen : (encProd encUnary encTransitionData (a.1, input.1)).length ≤
      (C 2 * X + 1 + p).eval a.1 := by
    simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate, eval_add, eval_mul,
      eval_C, eval_X, eval_one]
    have hh := hp' a.1 input.1 ha'.1 hform
    omega
  have hword := (hq (a.1, input.1)).trans (eval_mono q hlen)
  simp only [Cslib.Encoding.length_encProd, encUnary_apply, List.length_replicate,
    eval_add, eval_mul, eval_C, eval_X, eval_one, eval_pow, eval_comp, encBits_apply]
  change (encClosedTransitionData (S.tp a.1) input.1).length ≤ _ at hword
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_one] at hword
  rw [← he, List.length_append, Sanity.Levelled.length_writeBits, Nat.mul_assoc]
  have hwidth := Nat.mul_le_mul_left 4 (hr a.1)
  omega

noncomputable def deriveVector (S : LevelledSetup) (a : ParsedCycle) : ProbComp DerivedVector :=
  (fun ds => ((S.tp a.1.1).t, a.1.2.N, a.2, ds)) <$>
    (drawDerivedBits (a.1.2.toPublic (S.tp a.1.1))).run

private theorem deriveVector_tidy (S : LevelledSetup)
    (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    (hadm : Statements.lem_admissible)
    {εD δ εL : ℝ} (htemplate : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∃ q : Polynomial ℕ, TidyTimedOn encParsedCycle encDerivedVector (deriveVector S)
      (fun _ : Unit => {a : ParsedCycle | a.1 ∈ DerivedBitSupported S ()})
      (fun _ a => q.eval (encParsedCycle a).length) := by
  obtain ⟨_, hgiven⟩ := ReadMachineAlt.slot_cost_read_timed hadm S htemplate htable
  have hθ := (zero_le_one : 0 ≤ (1 : ℚ)).trans htemplate.one_le_theta
  obtain ⟨_, hd⟩ := tidy_drawDerivedBits S hθ htable hgiven
  obtain ⟨_, hpre⟩ := hd.preprocess_polytime
    (U := fun _ : Unit => {a : ParsedCycle | a.1 ∈ DerivedBitSupported S ()})
    (fst encDerivedBitsInput encNat) (fun _ _ h => h)
  obtain ⟨p, hpair⟩ := hpre.pair (id' (encIn := encParsedCycle))
  obtain ⟨q, hmap⟩ := (show TidyTimedOn encParsedCycle (encProd encParsedCycle (encList encNat))
      (fun a => (fun ds => (a, ds)) <$> (drawDerivedBits (a.1.2.toPublic (S.tp a.1.1))).run)
      (fun _ : Unit => {a : ParsedCycle | a.1 ∈ DerivedBitSupported S ()})
      (fun _ a => (p + _).eval (encParsedCycle a).length) by
        simpa only [Polynomial.eval_add] using hpair).map_polytime
    (g := fun a => ((S.tp a.1.1.1).t, a.1.1.2.N, a.1.2, a.2)) (by
      let ha := fst encParsedCycle (encList encNat)
      let hl := ha.fst'.fst'
      have ht := (Efficiency.unary_t_at_lambda S htable).comp hl
      have hN := encTransitionData_N_polyTime ha.fst'.snd'
      exact ht.prod (hN.prod (ha.snd'.prod (snd encParsedCycle (encList encNat)))))
  exact ⟨q, hmap.congr fun a => by simp only [deriveVector, ProbComp.eval_map, PMF.map_comp]; rfl⟩

/-- Sample the capped one-call experiment on a publicly encoded CYC request. -/
noncomputable def cycleLinearInput (S : LevelledSetup) (a : CycleRequest) : ProbComp (List Bool) :=
  deriveVector S (decodeCycle S a) >>= linearTail

/-- Sample the capped paired experiment on a publicly encoded CYC request. -/
noncomputable def cycleQuadraticInputs (S : LevelledSetup) (a : CycleRequest) : ProbComp PackedCalls :=
  deriveVector S (decodeCycle S a) >>= quadraticTail

theorem cycleInputs_tidy (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (ha : Statements.lem_admissible)
    (S : LevelledSetup) (htable : ComputableInPolyTime S.paramTable encUnary encParamTable)
    {εD δ εL : ℝ} (htemplate : IsTemplate εD δ εL S.alpha S.theta S.delta') :
    ∃ p₁ p₂ : Polynomial ℕ,
      TidyTimedOn encCycleRequest encBits (cycleLinearInput S)
        (fun _ : Unit => {a | CycleRequestSupported S a}) (fun _ a => p₁.eval a.1) ∧
      TidyTimedOn encCycleRequest encPackedCalls (cycleQuadraticInputs S)
        (fun _ : Unit => {a | CycleRequestSupported S a}) (fun _ a => p₂.eval a.1) := by
  let U : Unit → Set CycleRequest := fun _ => {a | CycleRequestSupported S a}
  let V : Unit → Set DerivedVector := fun _ => Set.univ
  obtain ⟨_, hd⟩ := deriveVector_tidy S htable ha htemplate
  obtain ⟨_, hprep⟩ := hd.preprocess_polytime (U := U) (decodeCycle_polyTime S htable ha)
    (fun _ _ h => decodeCycle_supported hs hp ha S h)
  obtain ⟨_, hln⟩ := TidyTimedOn.of_isPPTOn (U := V) (size := fun _ a => (encDerivedVector a).length)
    isPPTOn_linearTail ⟨X, fun _ a _ => by rw [eval_X]⟩
  obtain ⟨_, hqn⟩ := TidyTimedOn.of_isPPTOn (U := V) (size := fun _ a => (encDerivedVector a).length)
    isPPTOn_quadraticTail ⟨X, fun _ a _ => by rw [eval_X]⟩
  obtain ⟨p₁, h₁⟩ := hprep.bind_polynomial hln (fun _ _ _ _ _ => Set.mem_univ _)
  obtain ⟨p₂, h₂⟩ := hprep.bind_polynomial hqn (fun _ _ _ _ _ => Set.mem_univ _)
  obtain ⟨q, hwidth⟩ := cycleRequest_length_le hs hp ha S htable
  obtain ⟨t₁, ht₁, hb₁⟩ := h₁
  obtain ⟨t₂, ht₂, hb₂⟩ := h₂
  exact ⟨p₁.comp q, p₂.comp q,
    ⟨t₁, ht₁, fun i a hai => by dsimp only; rw [eval_comp]; exact (hb₁ i a hai).trans (eval_mono _ (hwidth a hai))⟩,
    ⟨t₂, ht₂, fun i a hai => by dsimp only; rw [eval_comp]; exact (hb₂ i a hai).trans (eval_mono _ (hwidth a hai))⟩⟩

theorem cycleInputs_eq (S : LevelledSetup) (a : CycleRequest) (ht : S.Tests a.1) :
    let input := KDM.readCycleInput (S.tp a.1) a.2
    cycleLinearInput S a = (KDM.drawLinearInput (input.1.toPublic (S.tp a.1)) input.2).run ∧
      cycleQuadraticInputs S a =
        (KDM.drawQuadraticInputs (input.1.toPublic (S.tp a.1)) input.2).run := by
  obtain ⟨hl, hi⟩ := decodeCycle_eq S a ht
  generalize hd : decodeCycle S a = parsed at hl hi
  rcases parsed with ⟨⟨n, key⟩, ch⟩
  change n = a.1 at hl
  subst n
  change (key, ch) = KDM.readCycleInput (S.tp a.1) a.2 at hi
  dsimp only
  rw [cycleLinearInput, cycleQuadraticInputs, hd, ← hi]
  constructor
  · simp [deriveVector, linearTail, KDM.drawLinearInput, KDM.drawBitVector,
      drawRun_bind, drawRun_pure, encodeRerandomized, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      TransitionData.toPublic]
  · simp [deriveVector, quadraticTail, KDM.drawQuadraticInputs, KDM.drawBitVector,
      drawRun_bind, drawRun_pure, encodeRerandomized, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      TransitionData.toPublic]

private theorem length_encodeRerandomized (a : DerivedVector) (units : List ℕ) :
    (encodeRerandomized a units).length = 4 * a.1 * (4 * a.1 + 2) := by
  simp only [encodeRerandomized, encExponentCiphertextView, List.length_append, List.length_flatMap,
    Sanity.Levelled.length_writeBits, List.map_const', List.sum_replicate, Nat.nsmul_eq_mul,
    List.length_ofFn]
  ring

theorem cycleLinearInput_length (S : LevelledSetup) (a : CycleRequest) {w : List Bool}
    (hw : w ∈ (cycleLinearInput S a).eval.support) :
    w.length = 4 * (S.prm a.1).t * (4 * (S.prm a.1).t + 2) := by
  simp only [cycleLinearInput, deriveVector, linearTail, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_apply, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hw
  obtain ⟨ds, _, us, _, rfl⟩ := hw
  exact length_encodeRerandomized _ _

theorem cycleQuadraticInputs_length (S : LevelledSetup) (a : CycleRequest) {q : PackedCalls}
    (hq : q ∈ (cycleQuadraticInputs S a).eval.support) :
    q.1.length = 4 * (S.prm a.1).t * (4 * (S.prm a.1).t + 2) ∧
      q.2.1.length = 4 * (S.prm a.1).t * (4 * (S.prm a.1).t + 2) := by
  simp only [cycleQuadraticInputs, deriveVector, quadraticTail, ProbComp.eval_bind, ProbComp.eval_map,
    PMF.bind_map, Function.comp_apply, ProbComp.eval_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hq
  obtain ⟨ds, _, us, _, coin, _, c, _, rfl⟩ := hq
  exact ⟨length_encodeRerandomized _ _, length_encodeRerandomized _ _⟩

end LevelledHE.Lib.MajorityAlt

end
