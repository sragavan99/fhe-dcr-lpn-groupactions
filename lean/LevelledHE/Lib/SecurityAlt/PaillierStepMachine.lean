module

public import LevelledHE.Lib.SecurityAlt.PaillierStepMachineBody
public import LevelledHE.Lib.SecureAlt.PaillierStepTestFactor
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Bind

/-! Strict PPT implementation and capped law of the simulator with its advised slot. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepMachine.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.SecurityAlt

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM LevelledHE.Lib.Security
open Efficiency EfficiencyAlt ComputableInPolyTime

abbrev PaillierMachineInput := PaillierMachineAdvice × ℕ
abbrev encPaillierMachineInput : PaillierMachineInput ↪ List Bool := encProd encPaillierMachineAdvice encNat

/-- Draw the factor table, using the fixed exhausted view if any draw fails. -/
noncomputable def drawPaillierMachineView (a : PaillierMachineInput) : DrawComp View := do
  let raw ← drawPaillierMachineTable a.1.1
  (collectModulusTable raw).elim (pure (exhaustedPaillierView a.1.1.t)) fun factors =>
    drawMachineView (⟨a.1.1, a.2, factors⟩, a.1.2.1)

private abbrev AfterDraw := PaillierMachineInput × KeyGenOptionalFactors
private abbrev encAfterDraw : AfterDraw ↪ List Bool := encProd encPaillierMachineInput encKeyGenOptionalFactors

private theorem polyTime_collectModulusTable :
    ComputableInPolyTime collectModulusTable encKeyGenOptionalFactors (encSilentOption encKeyGenFactorTables) :=
  polyTime_keyGenFactorTables

private theorem polyTime_exhaustedPaillierView :
    ComputableInPolyTime exhaustedPaillierView encUnary encPaillierAux := by
  have hBits := polyTime_writeBits (unary_mul' (const 4) (id' (encIn := encUnary))) (const 0)
  have h := encPaillierAux_mk_polyTime (const (.modulus 0)) (const .zero) hBits
  refine h.of_enc_eq fun t => congrArg encPaillierAux ?_
  simp only [exhaustedPaillierView, writeBits, Nat.zero_testBit, List.ofFn_const]

private theorem polyTime_plannedState :
    ComputableInPolyTime (fun a : AfterDraw × KeyGenFactorTables =>
      (⟨a.1.1.1.1, a.1.1.2, a.2⟩, a.1.1.1.2.1))
      (encProd encAfterDraw encKeyGenFactorTables) encPaillierPlannedState := by
  have hInput := (fst encAfterDraw encKeyGenFactorTables).fst'
  have hState := encPaillierMachineState_mk_polyTime hInput.fst'.fst' hInput.snd'
    (snd encAfterDraw encKeyGenFactorTables)
  exact hState.prod hInput.fst'.snd'.fst'

set_option maxHeartbeats 1500000 in
private theorem isPPTOn_drawPaillierMachineView :
    IsPPTOn encPaillierMachineInput encPaillierAux (fun a => (drawPaillierMachineView a).run) := by
  let ei := encPaillierMachineInput
  have hInput := fst ei encKeyGenOptionalFactors
  have ht := encPaillierMachineShape_t_polyTime hInput.fst'.fst'
  have hNone := (polyTime_exhaustedPaillierView.comp ht).isPPTOn
  have hCollect := polyTime_collectModulusTable.comp (snd ei encKeyGenOptionalFactors)
  have hNext := IsPPTOn.optionElim (onSome := fun (p : AfterDraw) factors =>
    (drawMachineView (⟨p.1.1.1, p.1.2, factors⟩, p.1.1.2.1)).run)
    hCollect hNone (isPPTOn_drawMachineView.preprocess polyTime_plannedState)
  have hTable := isPPTOn_drawPaillierMachineTable.preprocess (fst encPaillierMachineAdvice encNat).fst'
  refine (hTable.bind_with (second := fun p raw => (collectModulusTable raw).elim
    (pure (exhaustedPaillierView p.1.1.t)) fun factors =>
      (drawMachineView (⟨p.1.1, p.2, factors⟩, p.1.2.1)).run) hNext).congr fun p => ?_
  simp only [drawPaillierMachineView, drawRun_bind, ProbComp.eval_bind]
  congr 1
  funext raw
  cases collectModulusTable raw <;> simp only [Option.elim_none, Option.elim_some, drawRun_pure]

private theorem prime_factors_of_mem_draw {t v : ℕ} {pq : KeyGenFactors}
    (hpq : some pq ∈ OracleComp.supportWith (fun q : SamplerRequest => (q.sampler.run.eval).support)
      (drawModulus t v)) : pq.1.Prime ∧ pq.2.Prime ∧ pq.1 ≠ pq.2 := by
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_query] at hpq
  obtain ⟨a, ha, h⟩ := hpq
  cases a with
  | none => simp at h
  | some p =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query] at h
    obtain ⟨a, hb, h⟩ := h
    cases a with
    | none => simp at h
    | some q =>
      have hpq : pq = (p, q) := by simpa using h
      subst pq
      have hp := Sanity.Samplers.good_of_mem_support_prime ha
      have hq := Sanity.Samplers.good_of_mem_support_prime hb
      exact ⟨hp.1, hq.1, fun e => hq.2 (congrArg some e.symm)⟩

private theorem exponent_of_drawTemplateTable {P : SchemeParams} {v L : ℕ} {s : PaillierSlot}
    {raw : KeyGenOptionalFactors} {table : KeyGenFactorTables}
    (hraw : raw ∈ (drawTemplateTable P v L s).run.eval.support)
    (hCollect : collectModulusTable raw = some table)
    (place : ModulusPlace) (hp : place.Valid L P.Gamma) (Q : ℕ) :
    exponentFromFactors Q (rawFactorsAt table place) = decExp (rawTableModulus table.1 table.2 place) Q := by
  rw [Sanity.Samplers.support_run] at hraw
  rw [rawTableModulus_eq_modOf]
  by_cases he : place = paillierModulusPlace P s
  · subst place
    rw [support_drawTemplateTable_factors_selected hraw hCollect hp]
    exact exponentFromFactors_zero Q
  · exact exponentFromFactors_eq Q (prime_factors_of_mem_draw
      (support_drawTemplateTable_factors hraw hCollect hp he))

theorem eval_drawPaillierMachineView_eq (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) (N : ℕ) :
    (drawPaillierMachineView (paillierMachineAdvice P v L b s, N)).run.eval =
      (drawPaillierTemplate P v L b s N).run.eval := by
  simp only [drawPaillierMachineView, drawPaillierTemplate, drawRun_bind, ProbComp.eval_bind]
  change ((drawPaillierMachineTable (paillierMachineShape P v L b s)).run.eval).bind _ = _
  rw [drawPaillierMachineTable_eq]
  apply PMF.bind_congr_on_support
  intro raw hraw
  cases hk : collectModulusTable raw with
  | none => rfl
  | some table =>
    exact congrArg (fun p : DrawComp View => p.run.eval)
      (drawMachineView_eq P v L b s N table (exponent_of_drawTemplateTable hraw hk))

/-- Output the framed view and the selected plaintext. -/
def paillierMachineOutput (a : PaillierMachineInput) (view : View) : List Bool × ℕ :=
  (encPaillierAux view, readPaillierPlaintext a.1.2.2 a.2 a.1.1.bit view)

private theorem polyTime_paillierMachineOutput :
    ComputableInPolyTime (fun a : PaillierMachineInput × View => paillierMachineOutput a.1 a.2)
      (encProd encPaillierMachineInput encPaillierAux) (encProd encBits encNat) := by
  have hIn := fst encPaillierMachineInput encPaillierAux
  have hView := snd encPaillierMachineInput encPaillierAux
  have hBit := encPaillierMachineShape_bit_polyTime hIn.fst'.fst'
  have hRead := readPaillierPlaintext_polyTime.comp
    (((hIn.snd'.prod hBit).prod hView).prod hIn.fst'.snd'.snd')
  exact (encoding_comp hView).prod hRead

noncomputable def runPaillierMachine (a : PaillierMachineInput) : ProbComp (List Bool × ℕ) :=
  paillierMachineOutput a <$> (drawPaillierMachineView a).run

/-- An advised strict-PPT simulator and its output law on every canonical advice word. -/
theorem exists_paillierTemplate_machine :
    ∃ Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × ℕ),
      IsPPTOn encAdvisedInput (encProd encBits encNat) Sim ∧
        ∀ n (P : SchemeParams) v L b s N,
          (Sim ((n, encPaillierMachineAdvice (paillierMachineAdvice P v L b s)), encNat N)).eval =
            (drawPaillierTemplate P v L b s N).run.eval.map
              (fun view => (encPaillierAux view, readPaillierPlaintext s N b view)) := by
  have hRun : IsPPTOn encPaillierMachineInput (encProd encBits encNat) runPaillierMachine :=
    isPPTOn_drawPaillierMachineView.map_with (f := paillierMachineOutput) polyTime_paillierMachineOutput
  obtain ⟨Sim, hSim, hLaw⟩ := LevelledHE.Lib.SecureAlt.exists_paillierSimulator_of_typed hRun
  refine ⟨Sim, hSim, ?_⟩
  intro n P v L b s N
  rw [hLaw, runPaillierMachine, ProbComp.eval_map, eval_drawPaillierMachineView_eq]
  rfl

end LevelledHE.Lib.SecurityAlt

end
