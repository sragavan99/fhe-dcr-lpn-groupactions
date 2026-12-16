module

public import LevelledHE.Lib.GClosed.DecWhole
public import LevelledHE.Lib.EfficiencyAlt.DecMachinePrefix
public import LevelledHE.Lib.GSetupAlt.DecMachine
import LevelledHE.Lib.GSetupAlt.ReplayWidths
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encNat encBool length_encProd)

def decCutoffBound (W : Polynomial ℕ) (lam : ℕ) : ℕ :=
  closedEvalWidth (G.params lam) + (2 * W.eval lam + 2)

def decTruncate (limit : ℕ → ℕ) (x : ClosedDecInput) : ClosedDecInput :=
  (x.1, x.2.1, x.2.2.take (limit x.1))

theorem decCutoffBound_polyTime (W : Polynomial ℕ) :
    ComputableInPolyTime (decCutoffBound W) encUnary encUnary := by
  have hw := unary_mul' (const 2) (unary_eval W)
  have he := unary_add' (const 1) Lib.GSetupAlt.levelledOutputWidth_unary
  exact unary_add' he (unary_add' hw (const 2))

private def closedDecWidthFits (W : Polynomial ℕ) (x : ℕ × OpenClosedKey) : Bool :=
  decide (x.2.elim 0 (fun fields => fields.2.1.pointBits) ≤ W.eval x.1)

private theorem closedDecWidthFits_polyTime (W : Polynomial ℕ) :
    ComputableInPolyTime (closedDecWidthFits W) (encProd encUnary encOpenClosedKey) encBool := by
  let e := encProd encUnary encOpenClosedKey
  have ht := snd encUnary encOpenClosedKey
  let fields := encClosedDecFields
  have hfields := snd e fields
  have hwidth := headerFields_polyTime.comp hfields.snd'.fst'
  have hg := optionElimWithInput
    (body := fun _ (x : ClosedDecFields) => x.2.1.pointBits) ht (const 0) hwidth.snd'.fst'
  have hp := unary_to_binary.comp ((unary_eval W).comp (fst encUnary encOpenClosedKey))
  exact binary_le' hg hp

@[no_expose] def closedDecFits (F : ActionFamily) (W : Polynomial ℕ) (x : ClosedDecInput) : Bool :=
  closedDecWidthFits W (x.1, parsedDecKey F x)

private theorem closedDecFits_safe (F : ActionFamily) (W : Polynomial ℕ) (x : ClosedDecInput)
    (h : closedDecFits F W x = true) :
    closedDecCutoff F (G.params x.1) x.2.1 ≤ decCutoffBound W x.1 := by
  simp only [closedDecFits, closedDecWidthFits, decide_eq_true_eq] at h
  unfold closedDecCutoff decCutoffBound
  change max (closedEvalWidth (G.params x.1))
    ((parsedDecKey F x).elim 0 (fun (_, desc, _) => 1 + 2 * desc.pointBits)) + 1 ≤ _
  cases he : parsedDecKey F x with
  | none => simp only [Option.elim_none, max_eq_left (Nat.zero_le _)]; omega
  | some fields =>
    obtain ⟨pp, desc, word⟩ := fields
    rw [he] at h
    simp only [Option.elim_some] at h ⊢
    have hmax : max (closedEvalWidth (G.params x.1)) (1 + 2 * desc.pointBits) ≤
        closedEvalWidth (G.params x.1) + 2 * W.eval x.1 + 1 := by
      rw [max_le_iff]
      omega
    omega

theorem closedDecFits_supported (F : ActionFamily) (W : Polynomial ℕ)
    (hW : ∀ lam, F.pointBits (G.params lam).b ≤ W.eval lam) (x : ClosedDecInput)
    (hx : (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1) :
    closedDecFits F W x = true := by
  obtain ⟨keys, hk, hkey⟩ := hx
  unfold closedDecFits closedDecWidthFits parsedDecKey
  rw [← hkey]
  rcases supportedClosedSecretKey_shape F (G.params x.1) hk with ⟨_, he⟩ | ⟨D, tape, secret, hD, _, _, he⟩
  · simp only [he, Option.elim_none, Nat.zero_le, decide_true]
  · rw [he]
    simp only [Option.elim_some, Lib.GCycle.cycleDescriptionHeader, F.pointWidth _ _ _ hD,
      decide_eq_true_eq]
    exact hW x.1

private theorem closedPrefix_length (limit : ℕ → ℕ) (x : ClosedDecInput) :
    (encClosedDecInput (decTruncate limit x)).length ≤ 2 * x.1 + 2 * x.2.1.length + limit x.1 + 2 := by
  simp only [encClosedDecInput, decTruncate, length_encProd, encUnary_apply, List.length_replicate,
    encBits_apply]
  have htake := List.length_take_le (limit x.1) x.2.2
  omega

theorem closedDecFits_clock (F : ActionFamily) (W : Polynomial ℕ) :
    ∃ (T S : ClosedDecInput → ℕ) (P : Polynomial ℕ),
      ComputableInO (closedDecFits F W) encClosedDecInput encBool T S ∧
      ∀ x, (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1 →
        T x ≤ P.eval x.1 := by
  let e := encClosedDecInput
  let encPair := encProd encUnary encOpenClosedKey
  let zero : ℕ → ℕ := fun _ => 0
  let trunc := decTruncate zero
  have h0 : ComputableInO zero encUnary encUnary (fun b => (encUnary b).length)
      (fun b => (encUnary b).length) := (ComputableInDegree.const _).inO_one
  have hPrefix := Lib.EfficiencyAlt.takeAfterTwoFrames encBits h0
  obtain ⟨pT, pS, hpT, _, hParse⟩ := parseInput_polyTime.exists_computableInO
  obtain ⟨kT, kS, kP, hKey, hKeyTime⟩ := closedReadKey_clock F
  have hlam : ComputableInO (fun x => x.1) e encUnary (fun x => (e x).length)
      (fun x => (e x).length) := ComputableInO.fst encUnary (encProd encBits encBits)
  have hPair : ComputableInO (fun x => (x.1, parsedDecKey F x)) e encPair
      (fun x => (e x).length + (pT x + kT (parseInput x)))
      (fun x => (e x).length + (pS x + kS (parseInput x))) :=
    hlam.prod (hKey.comp hParse)
  obtain ⟨dT, dS, hdT, _, hTest⟩ := (closedDecWidthFits_polyTime W).exists_computableInO
  have hFull := (hTest.comp hPair).comp hPrefix
  let X := {x : ClosedDecInput // (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1}
  let size (a : X) := a.1.1
  obtain ⟨PW, hPW⟩ := closedKeyLaw_widths F
  have hSK : PolyBounded size (fun a => a.1.2.1.length) :=
    (PolyBounded.of_polynomiallyBounded size (PolynomiallyBounded.polynomial_eval PW)).mono fun a => by
      obtain ⟨keys, hk, hkey⟩ := a.2
      rw [← hkey]
      exact (le_max_right keys.evalKey.length keys.secretKey.length).trans
        ((le_max_right _ _).trans (hPW a.1.1 keys hk))
  have hLen : PolyBounded size (fun a => (e (trunc a.1)).length) := by
    refine (((PolyBounded.const 2).mul PolyBounded.self).add
      ((PolyBounded.const 2).mul hSK)).add (PolyBounded.const 2) |>.mono ?_
    intro a
    simpa only [zero, Nat.add_zero, e, trunc, size] using closedPrefix_length zero a.1
  have hPT := hpT.comp hLen
  have hKat := inO_output_polyBounded hParse hPT
  have hB := PolyBounded.of_polynomiallyBounded size Lib.GSetup.params_b_polynomiallyBounded
  have hKT : PolyBounded size (fun a => kT (parseInput (trunc a.1))) := by
    refine ((PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval kP)).comp
      (hKat.add hB)).mono ?_
    intro a
    obtain ⟨keys, hk, hkey⟩ := a.2
    exact hKeyTime _ _ (hkey ▸ readFrame_supported F (G.params a.1.1) hk)
  have hPairT := hLen.add (hPT.add hKT)
  have hPairL := inO_output_polyBounded hPair hPairT
  have hPrefixT : PolyBounded size (fun a => (encUnary a.1.1).length +
      (encBits a.1.2.1).length + (encUnary a.1.1).length) := by
    simpa only [encUnary_apply, List.length_replicate, encBits_apply, id_eq] using
      (PolyBounded.self.add hSK).add PolyBounded.self
  obtain ⟨bound, hb, hClock⟩ := hPrefixT.add (hPairT.add (hdT.comp hPairL))
  obtain ⟨P, hP⟩ := hb.exists_polynomial_le
  refine ⟨_, _, P, hFull.of_enc_eq (fun x => congrArg encBool ?_), fun x hx =>
    (hClock (⟨x, hx⟩ : X)).trans (hP x.1).2⟩
  rfl

private def prefixCost (fits : ClosedDecInput → Bool) (cutoff : ℕ → ℕ)
    (test dec : ClosedDecInput → ℕ) (limit : ℕ → ℕ) (x : ClosedDecInput) : ℕ :=
  test x + if fits x then
    (encUnary x.1).length + (encBits x.2.1).length + limit x.1 + dec (decTruncate cutoff x)
  else dec x

private theorem prefix_machine {fits dec : ClosedDecInput → Bool} {cutoff : ℕ → ℕ}
    {T S tT tS : ClosedDecInput → ℕ} {pT pS : ℕ → ℕ}
    (hDec : ComputableInO dec encClosedDecInput encBool T S)
    (hFits : ComputableInO fits encClosedDecInput encBool tT tS)
    (hLimit : ComputableInO cutoff encUnary encUnary pT pS)
    (hValue : ∀ x, fits x = true → dec (decTruncate cutoff x) = dec x) :
    ComputableInO dec encClosedDecInput encBool
      (prefixCost fits cutoff tT T pT) (prefixCost fits cutoff tS S pS) := by
  have hPre := Lib.EfficiencyAlt.takeAfterTwoFrames encBits hLimit
  refine (hFits.ite (hDec.comp hPre) hDec).of_enc_eq fun x => congrArg encBool ?_
  change dec x = if fits x then dec (decTruncate cutoff x) else dec x
  split
  · rename_i h
    exact (hValue x h).symm
  · rfl

private theorem polyClock_of_unary {f : ℕ → ℕ} (h : PolyBounded (fun x => (encUnary x).length) f) :
    ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n := by
  have hf : PolyBounded (fun x : ℕ => x) f := by
    simpa only [encUnary_apply, List.length_replicate] using h
  obtain ⟨_, hbound, hle⟩ := hf
  obtain ⟨P, hP⟩ := hbound.exists_polynomial_le
  exact ⟨P, fun n => (hle n).trans (hP n).2⟩

private theorem polyClock_of_unary_machine {f : ℕ → ℕ}
    (h : ComputableInPolyTime f encUnary encUnary) :
    ∃ P : Polynomial ℕ, ∀ n, f n ≤ P.eval n := by
  apply polyClock_of_unary
  refine h.polyBounded_length.mono fun x => ?_
  simp only [encUnary_apply, List.length_replicate]
  exact Nat.le_refl _

private theorem prefix_clock {U : Set ClosedDecInput} {fits : ClosedDecInput → Bool}
    {cutoff pT : ℕ → ℕ} {T tT : ClosedDecInput → ℕ} (P tP W L R : Polynomial ℕ)
    (hFits : ∀ x ∈ U, fits x = true)
    (hKeyLength : ∀ x ∈ U, x.2.1.length ≤ W.eval x.1)
    (hCutoff : ∀ n, cutoff n ≤ L.eval n) (hLimit : ∀ n, pT n ≤ R.eval n)
    (hDec : ∀ x ∈ U, T x ≤ P.eval (encClosedDecInput x).length)
    (hTrunc : ∀ x ∈ U, decTruncate cutoff x ∈ U)
    (hTest : ∀ x ∈ U, tT x ≤ tP.eval x.1) :
    ∃ Q : Polynomial ℕ, ∀ x ∈ U, prefixCost fits cutoff tT T pT x ≤ Q.eval x.1 := by
  let Enc := 2 * Polynomial.X + 2 * W + L + 2
  let Q := tP + Polynomial.X + W + R + P.comp Enc
  refine ⟨Q, fun x hx => ?_⟩
  have hLength : (encClosedDecInput (decTruncate cutoff x)).length ≤ Enc.eval x.1 := by
    have hPrefix := closedPrefix_length cutoff x
    have hW := hKeyLength x hx
    have hL := hCutoff x.1
    simp only [Enc, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  have hd := (hDec _ (hTrunc x hx)).trans (Polynomial.eval_mono P hLength)
  have ht := hTest x hx
  have hw := hKeyLength x hx
  have hr := hLimit x.1
  simp only [prefixCost, hFits x hx, ite_true, encUnary_apply, List.length_replicate,
    encBits_apply, Q, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_comp]
  omega

private theorem detTimedOn_of_inO {U : Set ClosedDecInput} {f : ClosedDecInput → Bool}
    {T S : ClosedDecInput → ℕ} (Q : Polynomial ℕ) (h : ComputableInO f encClosedDecInput encBool T S)
    (hTime : ∀ x ∈ U, T x ≤ Q.eval x.1) :
    ∃ P : Polynomial ℕ, DetTimedOn encClosedDecInput encBool f (fun _ : Unit => U)
      (fun _ x => P.eval x.1) := by
  obtain ⟨c, hm, _⟩ := h
  refine ⟨Polynomial.C c * (Q + 1), _, _, hm, fun _ x hx => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.mul_le_mul_left c (Nat.add_le_add_right (hTime x hx) 1)

theorem supported_secretKey_length (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ x : ClosedDecInput,
      (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1 →
      x.2.1.length ≤ P.eval x.1 := by
  obtain ⟨P, hP⟩ := closedKeyLaw_widths F
  refine ⟨P, fun x ⟨keys, hk, hkey⟩ => ?_⟩
  rw [← hkey]
  exact (le_max_right keys.evalKey.length keys.secretKey.length).trans
    ((le_max_right _ _).trans (hP x.1 keys hk))

private theorem decryptOn_raw (F : ActionFamily) (x : ClosedDecInput) :
    (closedScheme F).decryptOn x = closedDec F (G.params x.1) x.2.1 x.2.2 := rfl

private theorem decryptOn_take (F : ActionFamily) (x : ClosedDecInput) (cap : ℕ)
    (hcap : closedDecCutoff F (G.params x.1) x.2.1 ≤ cap) :
    (closedScheme F).decryptOn (x.1, x.2.1, x.2.2.take cap) = (closedScheme F).decryptOn x := by
  rw [decryptOn_raw, decryptOn_raw]
  exact closedDec_take_of_cutoff_le F (G.params x.1) x.2.1 x.2.2 hcap

theorem closedDecTruncate_eq (F : ActionFamily) (W : Polynomial ℕ) (x : ClosedDecInput)
    (hx : closedDecFits F W x = true) :
    (closedScheme F).decryptOn (decTruncate (decCutoffBound W) x) = (closedScheme F).decryptOn x :=
  decryptOn_take F x (decCutoffBound W x.1) (closedDecFits_safe F W x hx)

theorem detTimedOn_guardedPrefix {U : Set ClosedDecInput} {fits dec : ClosedDecInput → Bool}
    {cutoff : ℕ → ℕ} {T S tT tS : ClosedDecInput → ℕ} (P tP K : Polynomial ℕ)
    (hDec : ComputableInO dec encClosedDecInput encBool T S)
    (hFits : ComputableInO fits encClosedDecInput encBool tT tS)
    (hCut : ComputableInPolyTime cutoff encUnary encUnary)
    (hValue : ∀ x, fits x = true → dec (decTruncate cutoff x) = dec x)
    (hGuard : ∀ x ∈ U, fits x = true)
    (hKeyLength : ∀ x ∈ U, x.2.1.length ≤ K.eval x.1)
    (hClock : ∀ x ∈ U, T x ≤ P.eval (encClosedDecInput x).length)
    (hTrunc : ∀ x ∈ U, decTruncate cutoff x ∈ U)
    (hFitsClock : ∀ x ∈ U, tT x ≤ tP.eval x.1) :
    ∃ Q : Polynomial ℕ, DetTimedOn encClosedDecInput encBool dec (fun _ : Unit => U)
      (fun _ x => Q.eval x.1) := by
  obtain ⟨pT, pS, hpT, _, hLimit⟩ := hCut.exists_computableInO
  obtain ⟨L, hL⟩ := polyClock_of_unary_machine hCut
  obtain ⟨R, hR⟩ := polyClock_of_unary hpT
  obtain ⟨Q, hQ⟩ := prefix_clock P tP K L R hGuard hKeyLength hL hR hClock hTrunc hFitsClock
  exact detTimedOn_of_inO Q (prefix_machine hDec hFits hLimit hValue) hQ

private abbrev DecDomain (F : ActionFamily) : Set ClosedDecInput :=
  {x | (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1}

private theorem closedDecTrunc_supported (F : ActionFamily) (cutoff : ℕ → ℕ)
    (x : ClosedDecInput) (hx : x ∈ DecDomain F) : decTruncate cutoff x ∈ DecDomain F := hx

private theorem closeWithGuard (F : ActionFamily) (W P tP K : Polynomial ℕ)
    (hWidth : ∀ lam, F.pointBits (G.params lam).b ≤ W.eval lam)
    {T S tT tS : ClosedDecInput → ℕ}
    (hDec : ComputableInO (closedScheme F).decryptOn encClosedDecInput encBool T S)
    (hFits : ComputableInO (closedDecFits F W) encClosedDecInput encBool tT tS)
    (hK : ∀ x ∈ DecDomain F, x.2.1.length ≤ K.eval x.1)
    (hClock : ∀ x ∈ DecDomain F, T x ≤ P.eval (encClosedDecInput x).length)
    (hFitsClock : ∀ x ∈ DecDomain F, tT x ≤ tP.eval x.1) :
    ∃ P : Polynomial ℕ, DetTimedOn encClosedDecInput encBool (closedScheme F).decryptOn
      (fun _ : Unit => DecDomain F) (fun _ x => P.eval x.1) :=
  detTimedOn_guardedPrefix (U := DecDomain F) (cutoff := decCutoffBound W)
    P tP K hDec hFits (decCutoffBound_polyTime W) (closedDecTruncate_eq F W)
    (closedDecFits_supported F W hWidth) hK hClock (closedDecTrunc_supported F _) hFitsClock

private theorem closedDec_detTimedOn_of_width (F : ActionFamily) (W : Polynomial ℕ)
    (hWidth : ∀ lam, F.pointBits (G.params lam).b ≤ W.eval lam) :
    ∃ P : Polynomial ℕ, DetTimedOn encClosedDecInput encBool (closedScheme F).decryptOn
      (fun _ : Unit => DecDomain F) (fun _ x => P.eval x.1) := by
  obtain ⟨T, S, P, hDec, hClock⟩ := closedDec_whole_clock F
  obtain ⟨tT, tS, tP, hFits, hFitsClock⟩ := closedDecFits_clock F W
  obtain ⟨K, hK⟩ := supported_secretKey_length F
  exact closeWithGuard F W P tP K hWidth hDec hFits hK hClock hFitsClock

/-- Decrypt using only the bounded prefix when the parsed point width fits the
supported-key bound. The other branch preserves exactness on every raw key. -/
theorem closedDec_detTimedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, DetTimedOn encClosedDecInput encBool (closedScheme F).decryptOn
      (fun _ : Unit => {x | (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1})
      (fun _ x => P.eval x.1) := by
  obtain ⟨W, hW⟩ := (Lib.GSetupAlt.paramsPointWidth_polynomiallyBounded F).exists_polynomial_le
  exact closedDec_detTimedOn_of_width F W (fun lam => (hW lam).2)

end LevelledHE.Lib.GClosed
end
