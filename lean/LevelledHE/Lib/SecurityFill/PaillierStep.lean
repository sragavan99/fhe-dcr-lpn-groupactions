module

public import LevelledHE.Lib.SecurityFill.Format
public import LevelledHE.Lib.Security.PaillierStepCapped
public import LevelledHE.Lib.Security.PaillierStepPrimes
public import LevelledHE.Lib.SecurityAlt.PaillierStepMachine
public import LevelledHE.Proofs.lem_samplers
import LevelledHE.Lib.Efficiency.Enc
import LevelledHE.Lib.Efficiency.SamplerMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Bind

@[expose] public section

namespace LevelledHE.Lib.SecurityFill

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Lib.Security Lib.SecurityAlt Lib.Secure Lib.Efficiency Lib.EfficiencyAlt ComputableInPolyTime
open scoped ENNReal NNReal

/-- Encode the blank Paillier view and reduce the saved plaintext to its residue. -/
def paillierOutput (t : ℕ) (s : PaillierSlot) (N : ℕ) (b : Bool) (v : View) :
    List Bool × ℕ :=
  (encChainView (v.setChainCiphertext t (paillierPosition s) 0),
    readPaillierPlaintext s N b v % N)

abbrev PaillierSimAdvice := ℕ × PaillierSlot × PaillierMachineAdvice
abbrev encPaillierSimAdvice : PaillierSimAdvice ↪ List Bool :=
  encProd encUnary (encProd encPaillierTestSlot encPaillierMachineAdvice)

abbrev PaillierSimInput := PaillierSimAdvice × ℕ
abbrev encPaillierSimInput : PaillierSimInput ↪ List Bool := encProd encPaillierSimAdvice encNat

noncomputable def paillierAdvice (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) :
    List Bool :=
  encPaillierTestAdvice (P.t, s, encPaillierMachineAdvice (paillierMachineAdvice P v L b s))

private theorem exhaustedView_polyTime : ComputableInPolyTime exhaustedPaillierView encUnary encPaillierAux := by
  have hBits := polyTime_writeBits (unary_mul' (const 4) (id' (encIn := encUnary))) (const 0)
  have h := encPaillierAux_mk_polyTime (const (.modulus 0)) (const .zero) hBits
  refine h.of_enc_eq fun t => congrArg encPaillierAux ?_
  simp only [exhaustedPaillierView, writeBits, Nat.zero_testBit, List.ofFn_const]

private abbrev AfterDraw := PaillierMachineInput × KeyGenOptionalFactors
private abbrev encAfterDraw : AfterDraw ↪ List Bool := encProd encPaillierMachineInput encKeyGenOptionalFactors

private theorem plannedState_polyTime :
    ComputableInPolyTime (fun a : AfterDraw × KeyGenFactorTables =>
      (⟨a.1.1.1.1, a.1.1.2, a.2⟩, a.1.1.1.2.1))
      (encProd encAfterDraw encKeyGenFactorTables) encPaillierPlannedState := by
  have hInput := (fst encAfterDraw encKeyGenFactorTables).fst'
  have hState := encPaillierMachineState_mk_polyTime hInput.fst'.fst' hInput.snd'
    (snd encAfterDraw encKeyGenFactorTables)
  exact hState.prod hInput.fst'.snd'.fst'

set_option maxHeartbeats 1500000 in
/-- The typed machine for the view with the Paillier response omitted. -/
theorem isPPTOn_drawPaillierMachineView :
    IsPPTOn encPaillierMachineInput encPaillierAux (fun a => (drawPaillierMachineView a).run) := by
  let ei := encPaillierMachineInput
  have hInput := fst ei encKeyGenOptionalFactors
  have ht := encPaillierMachineShape_t_polyTime hInput.fst'.fst'
  have hNone := (exhaustedView_polyTime.comp ht).isPPTOn
  have hCollect := polyTime_keyGenFactorTables.comp (snd ei encKeyGenOptionalFactors)
  have hNext := IsPPTOn.optionElim (onSome := fun (p : AfterDraw) factors =>
    (drawMachineView (⟨p.1.1.1, p.1.2, factors⟩, p.1.1.2.1)).run)
    hCollect hNone (isPPTOn_drawMachineView.preprocess plannedState_polyTime)
  have hTable := isPPTOn_drawPaillierMachineTable.preprocess (fst encPaillierMachineAdvice encNat).fst'
  refine (hTable.bind_with (second := fun p raw => (collectModulusTable raw).elim
    (pure (exhaustedPaillierView p.1.1.t)) fun factors =>
      (drawMachineView (⟨p.1.1, p.2, factors⟩, p.1.2.1)).run) hNext).congr fun p => ?_
  simp only [drawPaillierMachineView, drawRun_bind, ProbComp.eval_bind]
  congr 1
  funext raw
  cases collectModulusTable raw <;> simp only [Option.elim_none, Option.elim_some, drawRun_pure]

private theorem paillierOutput_polyTime :
    ComputableInPolyTime (fun p : PaillierSimInput × View =>
      paillierOutput p.1.1.1 p.1.1.2.1 p.1.2 p.1.1.2.2.1.bit p.2)
      (encProd encPaillierSimInput encPaillierAux) (encProd encBits encNat) := by
  let ei := encPaillierSimInput
  have ha := (fst ei encPaillierAux).fst'
  have hN := (fst ei encPaillierAux).snd'
  have ht := ha.fst'
  have hs := ha.snd'.fst'
  have hv := snd ei encPaillierAux
  have hb := encPaillierMachineShape_bit_polyTime ha.snd'.snd'.fst'
  have hRead := readPaillierPlaintext_polyTime.comp (((hN.prod hb).prod hv).prod hs)
  have hBlank := insertPaillierCiphertext_polyTime.comp
    (((ht.prod (const 0)).prod hv).prod hs)
  refine ((encChainView_polyTime.comp hBlank).prod (binary_mod' hRead hN)).of_enc_eq fun p => ?_
  simp only [paillierOutput, Function.comp_def, insertPaillierCiphertext_eq]

/-- The strict PPT simulator writes the blank view required by the chain-step statement. -/
theorem exists_chainPaillierSimulator :
    ∃ sim : ChainInput → ProbComp (List Bool × ℕ),
      IsPPTOn encAdvisedInput (encProd encBits encNat) sim ∧
      ∀ lam P L b s N,
        (sim ((lam, paillierAdvice P (logLam lam) L b s), encNat N)).eval =
          (drawPaillierTemplate P (logLam lam) L b s N).run.eval.map
            (paillierOutput P.t s N b) := by
  let run (a : PaillierSimInput) :=
    paillierOutput a.1.1 a.1.2.1 a.2 a.1.2.2.1.bit <$>
      (drawPaillierMachineView (a.1.2.2, a.2)).run
  let ei := encPaillierSimInput
  have hp := (fst encPaillierSimAdvice encNat).snd'.snd'.prod (snd encPaillierSimAdvice encNat)
  have hRun : IsPPTOn ei (encProd encBits encNat) run :=
    (isPPTOn_drawPaillierMachineView.preprocess hp).map_with paillierOutput_polyTime
  obtain ⟨sim, hSim, hLaw⟩ := Lib.SecureAlt.exists_paillierSimulator_of_typed hRun
  refine ⟨sim, hSim, ?_⟩
  intro lam P L b s N
  change (sim ((lam, encPaillierSimAdvice (P.t, s, paillierMachineAdvice P (logLam lam) L b s)),
    encNat N)).eval = _
  rw [hLaw]
  simp only [run, ProbComp.eval_map, eval_drawPaillierMachineView_eq]
  rfl

theorem modulus_pos_of_isModulus {t N : ℕ} (hN : IsModulus t N) : 0 < N := by
  obtain ⟨p, q, hp, hq, _, _, _, _, _, rfl⟩ := hN
  exact Nat.mul_pos hp.pos hq.pos

theorem paillierOutput_supported (P : SchemeParams) (v L : ℕ) (b : Bool) (s : PaillierSlot) {N : ℕ}
    (hN : IsModulus P.t N)
    {out : List Bool × ℕ}
    (ho : out ∈ ((drawPaillierTemplate P v L b s N).run.eval.map
      (paillierOutput P.t s N b)).support) :
    out.2 < N ∧ ∃ aux : View, out.1 = encChainView (aux.setChainCiphertext P.t (paillierPosition s) 0) := by
  obtain ⟨aux, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ho
  exact ⟨Nat.mod_lt _ (modulus_pos_of_isModulus hN), aux, rfl⟩

/-- Insert a Paillier response into each auxiliary view and encode the result. -/
noncomputable def paillierTemplateWord (t : ℕ) (b : Bool) (s : PaillierSlot)
    (real : Bool) (sim : ℕ → PMF View) : PMF (List Bool) :=
  (paillierTemplateLaw t b s real sim).map fun input =>
    encChainView (insertPaillierCiphertext s t input.2.2 input.2.1)

private theorem paillierTemplateWord_close {t : ℕ} {b : Bool} {s : PaillierSlot} {real : Bool}
    {sim sim' : ℕ → PMF View} {ε : ℝ≥0∞}
    (h : ∀ D ∈ (dcrModulusLaw t).support, CloseTo (sim D.modulus) (sim' D.modulus) ε) :
    CloseTo (paillierTemplateWord t b s real sim) (paillierTemplateWord t b s real sim') ε := by
  apply CloseTo.map
  apply CloseTo.bind_right (dcrModulusLaw t)
  intro D hD
  exact (h D hD).bind_left _

private theorem encrypt_nat_mod (N m : ℕ) (ρ : ZMod (N ^ 2)) :
    encrypt N (↑(m % N) : ℤ) ρ = encrypt N (m : ℤ) ρ := by
  simp only [encrypt, res, Int.natCast_emod, Int.emod_emod]

private theorem format_paillierTemplateWord (t : ℕ) (b : Bool) (s : PaillierSlot) (real : Bool)
    (sim : ℕ → PMF View) (sim' : ℕ → PMF (List Bool × ℕ)) (format : List Bool → List Bool)
    (hSim : ∀ m ∈ (dcrModulusLaw t).support, sim' m.modulus = (sim m.modulus).map (paillierOutput t s m.modulus b))
    (hFormat : ∀ N v c,
      format (encPaillierInput (N, encChainView v, c)) =
        encChainView (v.setChainCiphertext t (paillierPosition s) c)) :
    paillierTemplateWord t b s real sim =
      (if real then paillierRealWord t sim' else paillierRandomWord t sim').map format := by
  unfold paillierTemplateWord paillierTemplateLaw
  cases real <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, paillierRealWord, paillierRandomWord,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  all_goals
    apply PMF.bind_congr_on_support
    intro m hm
    rw [hSim m hm, PMF.bind_map]
    apply congrArg (PMF.bind (sim m.modulus))
    funext v
    simp only [Function.comp_def, paillierOutput, paillierResponse, Bool.false_eq_true,
      ite_false, ite_true, encrypt_nat_mod, hFormat, insertPaillierCiphertext_eq,
      setChainCiphertext_replace]

set_option maxHeartbeats 1500000 in
/-- The capped simulator and strict reformatting preserve each experiment's law within the
chain's draw-budget error at the selected ciphertext. -/
theorem closeTo_paillierFormatter (S : LevelledSetup) (hθ : 1 ≤ S.theta)
    (lam L : ℕ) (b : Bool) (s : PaillierSlot) (hTests : S.Tests lam)
    (hs : s.Valid (S.prm lam) L) (real : Bool)
    (sim : ℕ → PMF (List Bool × ℕ)) (format : List Bool → List Bool)
    (hSim : ∀ N, let P := S.prm lam
      sim N = (drawPaillierTemplate P (logLam lam) L b s N).run.eval.map (paillierOutput P.t s N b))
    (hFormat : ∀ N v c, format (encPaillierInput (N, encChainView v, c)) =
      encChainView (v.setChainCiphertext (S.prm lam).t (paillierPosition s) c)) :
    let P := S.prm lam
    let cut := s.index P + if real then 1 else 0
    CloseTo (chainHybridWord S lam L b cut)
      ((if real then paillierRealWord P.t sim else paillierRandomWord P.t sim).map format)
      ((chainDrawBudget P L : ℝ≥0∞) * chainRequestError lam) := by
  let P := S.prm lam
  let cap := fun N => (drawPaillierTemplate P (logLam lam) L b s N).run.eval
  have hN (m : BalancedModulus.Desc) (hm : m ∈ (dcrModulusLaw P.t).support) : IsModulus P.t m.modulus :=
    isModulus_of_mem_dcrModulusLaw lem_samplers hTests.t_ge hm
  have hm : (drawModulus P.t (logLam lam)).exactEval = (dcrModulusLaw P.t).map (fun d => some d.val) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, h, _, _⟩ := lem_samplers
    exact h _ _ hTests.t_ge
  have hExact := chainHybrid_exact_paillierTemplate lem_samplers S lam L b s hTests hs real hN hm
  change CloseTo (chainHybridWord S lam L b _) _ _
  rw [chainHybridWord, hExact,
    ← format_paillierTemplateWord P.t b s real cap sim format (fun m _ => hSim m.modulus) hFormat]
  simp only [paillierTemplateWord, PMF.map_comp]
  exact paillierTemplateWord_close fun m hm =>
    (closeTo_paillierTemplate_capped_exact lem_samplers S hθ lam L b s m.modulus hTests (hN m hm)).symm

end LevelledHE.Lib.SecurityFill

end
