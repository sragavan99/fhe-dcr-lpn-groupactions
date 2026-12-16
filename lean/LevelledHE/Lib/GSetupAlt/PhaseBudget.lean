module

public import LevelledHE.Lib.GSetupAlt.PhaseFormat
public import LevelledHE.Lib.GSetupAlt.PhaseOperations
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Polynomial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open Cslib Turing.MultiTapeTM G P2
open Cslib.Encoding (length_encProd length_le_length_encList)

private theorem phaseTerm_encoding_length (width : ℕ) (term : RawPointPair width × ℚ) :
    (encProd encBits encRat (rawPointPairWord term.1, term.2)).length =
      4 * width + 1 + (encRat term.2).length := by
  simp only [length_encProd, encBits_apply, rawPointPairWord, List.length_append, List.length_ofFn]
  omega

private theorem phaseInput_workParameter (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ)) :
    (PhaseInput.ofRaw b order width J v terms).workParameter =
      b + J + v + (terms.map fun term => (encRat term.2).length).sum := by
  simp only [PhaseInput.workParameter, PhaseInput.ofRaw, List.map_map]
  congr 1

private theorem term_encoding_length_le {width : ℕ} (terms : List (RawPointPair width × ℚ))
    (term : RawPointPair width × ℚ) (h : term ∈ terms) :
    (encRat term.2).length ≤ (terms.map fun term => (encRat term.2).length).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

private theorem phaseInput_length_le (b order width J v : ℕ) (terms : List (RawPointPair width × ℚ))
    (horder : order < 2 ^ b) (hterms : terms.length ≤ J) :
    let input := PhaseInput.ofRaw b order width J v terms
    input.enc.length + phaseFieldsBudget (phaseFields input) ≤
      (input.workParameter + 1) * (16 * width + 8 * input.workParameter + 16) := by
  intro input
  let work := input.workParameter
  have hwork : work = b + J + v + (terms.map fun term => (encRat term.2).length).sum :=
    phaseInput_workParameter _ _ _ _ _ _
  have hlist := length_encList_le (encProd encBits encRat)
    (terms.map fun term => (rawPointPairWord term.1, term.2)) (b := 4 * width + 1 + work) (by
      intro term hterm
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hterm
      rw [phaseTerm_encoding_length]
      exact Nat.add_le_add_left ((term_encoding_length_le terms t ht).trans (by omega)) _)
  rw [List.length_map] at hlist
  have horderSize : (encNat order).length ≤ b := by
    rw [length_encNat_eq_size]
    exact Nat.size_le.mpr horder
  have hb := length_encNat_le_self b
  have hw := length_encNat_le_self width
  have hJ := length_encNat_le_self J
  have hv := length_encNat_le_self v
  change _ ≤ (work + 1) * (16 * width + 8 * work + 16)
  simp only [input, ← encPhaseFields_eq, encPhaseFields, phaseFields, PhaseInput.ofRaw,
    length_encProd, encPhaseTerms, phaseFieldsBudget, PhaseFields.b, PhaseFields.width, PhaseFields.J, PhaseFields.v]
  have hmul := Nat.mul_le_mul_right (2 * (4 * width + 1 + work) + 1)
    (show terms.length ≤ work by omega)
  rw [Nat.add_mul, Nat.one_mul]
  have hproduct : work * (2 * (4 * width + 1 + work) + 1) ≤
      work * (16 * width + 8 * work + 16) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The typed Phase inputs, their unary width budget, fresh registers and all operations
are bounded by one polynomial in the work parameter. -/
theorem phaseResources_polynomial (F : G.ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ b (D : G.GroupAction b) J v
      (terms : List (RawPointPair D.pointBits × ℚ)),
      F.ValidDescription D → terms.length ≤ J →
      let input := PhaseInput.ofRaw b D.order D.pointBits J v terms
      let n := input.workParameter
      input.enc.length + phaseFieldsBudget (phaseFields input) ≤ P.eval n ∧
      phaseQubits b D.pointBits J v terms.length ≤ P.eval n ∧
      (phaseProgramRaw b D.order D.pointBits J v terms).maxOperations false ≤ P.eval n ∧
      phaseTrialCap J v ≤ P.eval n := by
  obtain ⟨W, hW⟩ := F.pointSize.exists_polynomial_le
  let qlen (n : ℕ) := (n + 1) * (16 * W.eval n + 8 * n + 16)
  let qq (n : ℕ) := phaseQubits n (W.eval n) n n n
  let qops (n : ℕ) := phaseOperations n (W.eval n) n n n
  let qcap (n : ℕ) := phaseTrialCap n n
  have hlen : PolynomiallyBounded qlen := by dsimp only [qlen]; fun_prop
  have hq : PolynomiallyBounded qq := by
    dsimp only [qq, phaseQubits, phaseTermCap, rawTrialQubits, phaseRunQubits,
      actorAttemptQubits, trialTestQubits]
    fun_prop
  have hops : PolynomiallyBounded qops := by
    dsimp only [qops, phaseOperations, phaseTermCap, phaseTrialOperations, phaseEstimateOperations,
      phaseTestOperations, trialRepetitions]
    fun_prop
  have hcap : PolynomiallyBounded qcap := by dsimp only [qcap, phaseTrialCap]; fun_prop
  obtain ⟨P, hP⟩ := (((hlen.add hq).add hops).add hcap).exists_polynomial_le
  refine ⟨P, fun b D J v terms hD hterms => ?_⟩
  let input := PhaseInput.ofRaw b D.order D.pointBits J v terms
  let n := input.workParameter
  change input.enc.length + phaseFieldsBudget (phaseFields input) ≤ P.eval n ∧
    phaseQubits b D.pointBits J v terms.length ≤ P.eval n ∧
    (phaseProgramRaw b D.order D.pointBits J v terms).maxOperations false ≤ P.eval n ∧
    phaseTrialCap J v ≤ P.eval n
  have hn : n = b + J + v + (terms.map fun term => (encRat term.2).length).sum :=
    phaseInput_workParameter _ _ _ _ _ _
  have hb : b ≤ n := by omega
  have hJ : J ≤ n := by omega
  have hv : v ≤ n := by omega
  have hm := hterms.trans hJ
  have hw : D.pointBits ≤ W.eval n := by
    rw [F.pointWidth b D.pp D hD]
    exact (hW b).2.trans (Polynomial.eval_mono W hb)
  have hlen' : input.enc.length + phaseFieldsBudget (phaseFields input) ≤ qlen n := by
    apply (phaseInput_length_le b D.order D.pointBits J v terms D.orderUpper hterms).trans
    unfold qlen
    gcongr
  have hq' : phaseQubits b D.pointBits J v terms.length ≤ qq n := by
    unfold qq phaseQubits phaseTermCap rawTrialQubits phaseRunQubits actorAttemptQubits trialTestQubits
    gcongr
  have hops' : phaseOperations b D.pointBits J v terms.length ≤ qops n := by
    unfold qops phaseOperations phaseTermCap phaseTrialOperations phaseEstimateOperations
      phaseTestOperations trialRepetitions
    gcongr
  have hc' : phaseTrialCap J v ≤ qcap n := by unfold qcap phaseTrialCap; gcongr
  have htotal : qlen n + qq n + qops n + qcap n ≤ P.eval n := (hP n).2
  refine ⟨hlen'.trans (by omega), hq'.trans (by omega),
    (phaseOperations_bound b D.order D.pointBits J v terms).trans (hops'.trans (by omega)),
    hc'.trans (by omega)⟩

/-- The installed action-generator clock also bounds its unary workspace declaration and
its expanded gate list, uniformly over every tape of the advertised width. -/
theorem phaseActionCost_polynomial (F : G.ActionFamily) :
    ∃ (P : Polynomial ℕ) (T S : List Bool × List Bool → ℕ),
      ComputableInTimeAndSpace F.coh encCohInput ReversibleCircuit.enc T S ∧
      ∀ b (D : G.GroupAction b), F.ValidDescription D → ∀ tape : List Bool, tape.length = F.tapeBits b →
        let circuit := F.coh (D.pp, tape)
        T (D.pp, tape) + 3 * (F.tapeBits b) + circuit.workBits +
          (circuit.gates.flatMap ReversibleGate.expand).length ≤ P.eval b := by
  obtain ⟨Q, T, S, ⟨k, State, hfinite, tm, htm⟩, hT⟩ := F.cohTime
  obtain ⟨W, hW⟩ := F.tapeSize.exists_polynomial_le
  refine ⟨36 * Q + 3 * W, T, S, ⟨k, State, hfinite, tm, htm⟩, fun b D hD tape htape => ?_⟩
  let circuit := F.coh (D.pp, tape)
  have hpp : F.ValidWord b D.pp := (F.descriptionSupport b D.pp).mpr ⟨D, hD⟩
  have htime : T (D.pp, tape) ≤ Q.eval b := hT b _ ⟨hpp, htape⟩
  have hlen := ((htm (D.pp, tape)).length_output_le).trans htime
  change (ReversibleCircuit.enc circuit).length ≤ Q.eval b at hlen
  have hc : circuit.workBits + circuit.gates.length ≤ (ReversibleCircuit.enc circuit).length := by
    have hgl := length_le_length_encList ReversibleGate.enc circuit.gates
    simp only [ReversibleCircuit.enc, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
      length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hg : (circuit.gates.flatMap ReversibleGate.expand).length ≤ circuit.gates.length * 34 := by
    generalize circuit.gates = gates
    induction gates with
    | nil => simp
    | cons gate gates ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add (reversibleGate_expand_length_le gate) ih).trans_eq (Nat.add_comm _ _)
  have ht := (hW b).2
  change T (D.pp, tape) + 3 * (F.tapeBits b) + circuit.workBits +
    (circuit.gates.flatMap ReversibleGate.expand).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  omega

/-- The indexed controller and its uniform per-query clock on valid Phase inputs. -/
def PhaseCommandTimed (F : G.ActionFamily) : Prop :=
  ∃ (P : Polynomial ℕ) (T S : PhaseInput × ℕ × List Bool → ℕ),
    ComputableInTimeAndSpace PhaseInput.command
      (encProd PhaseInput.enc (encProd encNat Cslib.Encoding.encBits))
      (Cslib.Encoding.encOption Cslib.Encoding.encBits) T S ∧
    ∀ b (D : G.GroupAction b) J v (terms : List (RawPointPair D.pointBits × ℚ)),
      F.ValidDescription D → terms.length ≤ J → 1 ≤ J →
      let input := PhaseInput.ofRaw b D.order D.pointBits J v terms
      let steps := (phaseProgramRaw b D.order D.pointBits J v terms).maxOperations false
      ∀ step history, step ≤ steps → history.length ≤ step →
        T (input, step, history) ≤ P.eval input.workParameter

/-- Given the indexed controller, the builder, trial counts and coherent generator produce
the full work certificate with a single polynomial. -/
theorem phaseWorkBound_of_command (F : G.ActionFamily) (hcommand : PhaseCommandTimed F) :
    PhaseWorkBound F := by
  obtain ⟨c, d, hb⟩ := phaseBuilder_computable
  obtain ⟨R, hR⟩ := phaseResources_polynomial F
  obtain ⟨A, Tc, Sc, hcoh, hA⟩ := phaseActionCost_polynomial F
  obtain ⟨K, Tk, Sk, hcmd, hK⟩ := hcommand
  let bound := Polynomial.C c * (R + 1) * (3 * (R + 1) + 1) ^ d +
    R + R + (R + 1) * K + R * A
  refine ⟨bound, _, _, Tk, Sk, Tc, Sc, hb, hcmd, hcoh, ?_⟩
  intro b D J v terms hD hm hJ
  let input := PhaseInput.ofRaw b D.order D.pointBits J v terms
  let prog := phaseProgramRaw b D.order D.pointBits J v terms
  let qubits := phaseQubits b D.pointBits J v terms.length
  let steps := prog.maxOperations false
  let size := input.workParameter
  have heq : input.procedure = ⟨qubits, prog⟩ :=
    phaseInput_ofRaw_procedure b D.order D.pointBits J v terms
  have ⟨hwidth, hqubits, hsteps, hcap⟩ := hR b D J v terms hD hm
  have hbsize : b ≤ size := by
    change b ≤ (PhaseInput.ofRaw b D.order D.pointBits J v terms).workParameter
    rw [phaseInput_workParameter]
    omega
  have hbuild : c * (phaseFieldsBudget (phaseFields input) + 1) *
      (3 * (input.enc.length + phaseFieldsBudget (phaseFields input) + 1) + 1) ^ d ≤
        c * (R.eval size + 1) * (3 * (R.eval size + 1) + 1) ^ d := by
    change input.enc.length + phaseFieldsBudget (phaseFields input) ≤ R.eval size at hwidth
    have hbudget : phaseFieldsBudget (phaseFields input) ≤ R.eval size :=
      (Nat.le_add_left _ _).trans hwidth
    gcongr
  refine ⟨congrArg Procedure.qubits heq, K.eval size, A.eval size, ?_, ?_, ?_⟩
  · intro step history hstep hhistory
    refine ⟨hK b D J v terms hD hm hJ step history hstep hhistory, ?_⟩
    change input.procedure.program.command _ step history = _
    rw [heq]
    rfl
  · intro tape htape
    exact (hA b D hD tape htape).trans (Polynomial.eval_mono A hbsize)
  · simp only [bound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbuild hqubits) hsteps)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hsteps 1))) (Nat.mul_le_mul_right _ hcap)

end LevelledHE.Lib.GSetupAlt
end
