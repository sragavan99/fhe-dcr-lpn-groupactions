module

public import LevelledHE.Lib.GClosed.DecReady
public import LevelledHE.Lib.GClosed.KeyParser
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encNat encBool length_encProd)

private theorem machine_inO_of_time {α β : Type} {f : α → β} {ei : α ↪ List Bool}
    {eo : β ↪ List Bool} {T S : α → ℕ} (h : ComputableInTimeAndSpace f ei eo T S) :
    ComputableInO f ei eo T T := by
  obtain ⟨k, Q, hfin, tm, ht⟩ := h
  have hs : ComputableInTimeAndSpace f ei eo T (fun x => k * T x + k) :=
    ⟨k, Q, hfin, tm, fun x => (ht x).space_linear⟩
  refine ComputableInO.of_bounds hs (k + 1) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
  · rw [← Nat.mul_add_one]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · exact (ht x).length_output_le.trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))

private theorem ready_inO (F : ActionFamily) {TC SC : List Bool × List Bool → ℕ}
    (hC : ComputableInO F.coh encCohInput ReversibleCircuit.enc TC SC) :
    ∃ (T S : ClosedDecReady → ℕ) (P : Polynomial ℕ),
      ComputableInO (closedDecReady F) encClosedDecReady encBool T S ∧
      ∀ x, T x ≤ P.eval ((encClosedDecReady x).length + if ClosedDecNeedsCoh x then
        TC (decCohInput x) + (ReversibleCircuit.enc (F.coh (decCohInput x))).length else 0) := by
  let e := encClosedDecReady
  let e' := encProd e ReversibleCircuit.enc
  obtain ⟨tt, st, htt, _, hTest⟩ := closedDecNeedsCoh_polyTime.exists_computableInO
  obtain ⟨tc, sc, htc, _, hInput⟩ := decCohInput_polyTime.exists_computableInO
  obtain ⟨tr, sr, htr, _, hRead⟩ := closedDecReadyFresh_polyTime.exists_computableInO
  obtain ⟨tOther, sOther, hto, _, hOther⟩ := closedDecReadyOther_polyTime.exists_computableInO
  let fresh (x : ClosedDecReady) := (x, F.coh (decCohInput x))
  have hFresh : ComputableInO fresh e e'
      (fun x => (e x).length + (tc x + TC (decCohInput x)))
      (fun x => (e x).length + (sc x + SC (decCohInput x))) :=
    (ComputableInO.id' (encMid := e)).prod (hC.comp hInput)
  have hMachine := hTest.ite (hRead.comp hFresh) hOther
  let size (x : ClosedDecReady) := (e x).length + if ClosedDecNeedsCoh x then
    TC (decCohInput x) + (ReversibleCircuit.enc (F.coh (decCohInput x))).length else 0
  have hSize : PolyBounded size (fun x => (e x).length) :=
    PolyBounded.self.mono fun _ => Nat.le_add_right _ _
  have hTTime : PolyBounded size tt := htt.comp hSize
  have hCTime : PolyBounded size tc := htc.comp hSize
  have hOTime : PolyBounded size tOther := hto.comp hSize
  have hInspTime : PolyBounded size (fun x => if ClosedDecNeedsCoh x then
      TC (decCohInput x) else 0) :=
    PolyBounded.self.mono fun x => by
      dsimp only [size]
      split <;> omega
  let adjusted (x : ClosedDecReady) :=
    if ClosedDecNeedsCoh x then fresh x else (x, ReversibleCircuit.mk 0 [])
  have hAdj : PolyBounded size (fun x => (e' (adjusted x)).length) :=
    (((PolyBounded.const 2).mul hSize).add (PolyBounded.self.add
      (PolyBounded.const ((ReversibleCircuit.enc (.mk 0 [])).length + 1)))).mono fun x => by
      by_cases h : ClosedDecNeedsCoh x
      · simp only [adjusted, h, ite_true, e', fresh, length_encProd, size]
        omega
      · simp only [adjusted, h, ite_false, e', length_encProd, size]
        omega
  have hRTime := htr.comp hAdj
  have hBound := hTTime.add (((hSize.add hCTime).add hInspTime).add hRTime) |>.add hOTime
  obtain ⟨bound, hb, hclock⟩ := hBound
  obtain ⟨P, hP⟩ := hb.exists_polynomial_le
  refine ⟨_, _, P, hMachine.of_enc_eq (fun x => congrArg encBool ?_), ?_⟩
  · unfold closedDecReady
    by_cases h : ClosedDecNeedsCoh x <;> simp [h, fresh]
  · intro x
    apply Nat.le_trans ?_ ((hclock x).trans (hP (size x)).2)
    by_cases h : ClosedDecNeedsCoh x
    · simp only [h, decide_true, ite_true, adjusted]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      omega

theorem supportedClosedSecretKey_shape (F : ActionFamily) (p : Params) {keys : P2.QuantumKeys}
    (hkeys : keys ∈ (ProbComp.eval (closedKeyGen F p)).support) :
    (P2.readFrame keys.secretKey = none ∧ readClosedKey F p.b keys.secretKey = none) ∨
      ∃ (D : GroupAction p.b) (tape : List Bool) (secret : ℕ),
        F.ValidDescription D ∧ tape.length = F.tapeBits p.b ∧
        P2.readFrame keys.secretKey = some (D.pp, tape ++ writeBits p.b secret) ∧
        readClosedKey F p.b keys.secretKey =
          some (D.pp, Lib.GCycle.cycleDescriptionHeader F D, tape ++ writeBits p.b secret) := by
  rcases closedKeyGen_support F p hkeys with rfl | ⟨D, tape, origin, secret, actors, hD, ht, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨D, tape, secret, hD, ht, ?_, ?_⟩
    · change P2.readFrame (closedSecretKeyWord p.b D.pp tape secret) = _
      rw [closedSecretKeyWord, List.append_assoc, Lib.GCycle.readFrame_delimit_append]
    · change readClosedKey F p.b (closedSecretKeyWord p.b D.pp tape secret) = _
      rw [closedSecretKeyWord, List.append_assoc, readClosedKey_delimit hD]
      rfl

private theorem decCohInput_supported (F : ActionFamily) (p : Params) (D : GroupAction p.b)
    (tape : List Bool) (secret : ℕ) (ht : tape.length = F.tapeBits p.b) (ct : List Bool) :
    decCohInput ((p.b, p.nu, ct), D.pp, Lib.GCycle.cycleDescriptionHeader F D,
      tape ++ writeBits p.b secret) = (D.pp, tape) := by
  unfold decCohInput prepTapeBits
  dsimp only [Lib.GCycle.cycleDescriptionHeader]
  have he : F.tapeBits p.b ≤ (tape ++ writeBits p.b secret).length := by
    rw [List.length_append, ht]
    exact Nat.le_add_right _ _
  rw [Nat.min_eq_right he, ← ht, List.take_left]

abbrev ClosedDecInput := ℕ × List Bool × List Bool
abbrev encClosedDecInput : ClosedDecInput ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

def parseInput (x : ClosedDecInput) : ℕ × List Bool := ((G.params x.1).b, x.2.1)
private def decContext (x : ClosedDecInput) : ClosedDecContext :=
  ((G.params x.1).b, (G.params x.1).nu, x.2.2)

def parsedDecKey (F : ActionFamily) (x : ClosedDecInput) : OpenClosedKey :=
  readClosedKey F (G.params x.1).b x.2.1

private def decState (F : ActionFamily) (x : ClosedDecInput) : ClosedDecContext × OpenClosedKey :=
  (decContext x, parsedDecKey F x)

private abbrev encDecState := encProd encClosedDecContext encOpenClosedKey

theorem parseInput_polyTime :
    ComputableInPolyTime parseInput encClosedDecInput encClosedKeyParseInput := by
  have hlam := fst encUnary (encProd encBits encBits)
  exact (Lib.GSetupAlt.params_b_unary.comp hlam).prod (snd encUnary (encProd encBits encBits)).fst'

private theorem decContext_polyTime :
    ComputableInPolyTime decContext encClosedDecInput encClosedDecContext := by
  have hlam := fst encUnary (encProd encBits encBits)
  exact (Lib.GSetupAlt.params_b_unary.comp hlam).prod
    ((Lib.GSetupAlt.params_nu_unary.comp hlam).prod (snd encUnary (encProd encBits encBits)).snd')

private theorem machine_output_length {α β : Type} {f : α → β} {ei : α ↪ List Bool}
    {eo : β ↪ List Bool} {T S : α → ℕ} (h : ComputableInTimeAndSpace f ei eo T S) :
    ∀ x, (eo (f x)).length ≤ T x := by
  obtain ⟨_, _, _, _, ht⟩ := h
  exact fun x => (ht x).length_output_le

theorem inO_output_polyBounded {α β : Type} {f : α → β} {ei : α ↪ List Bool}
    {eo : β ↪ List Bool} {T S : α → ℕ} (h : ComputableInO f ei eo T S)
    {δ : Type} {size : δ → ℕ} {g : δ → α} (ht : PolyBounded size (fun x => T (g x))) :
    PolyBounded size (fun x => (eo (f (g x))).length) := by
  obtain ⟨c, hm, _⟩ := h
  exact ((PolyBounded.const c).mul (ht.add (PolyBounded.const 1))).mono
    fun x => machine_output_length hm (g x)

theorem closedReadKey_clock (F : ActionFamily) :
    ∃ (T S : ℕ × List Bool → ℕ) (P : Polynomial ℕ),
      ComputableInO (fun x => readClosedKey F x.1 x.2) encClosedKeyParseInput encOpenClosedKey T S ∧
      ∀ b sk, (∀ frame, P2.readFrame sk = some frame → F.ValidWord b frame.1) →
        T (b, sk) ≤ P.eval ((encClosedKeyParseInput (b, sk)).length + b) := by
  obtain ⟨PI, IT, IS, hI, hIT⟩ := F.inspectTime
  obtain ⟨T, S, P, hRead, hReadT⟩ := readClosedKey_inO F (machine_inO_of_time hI)
  let B (n : ℕ) := n + 2 * PI.eval n
  have hB : PolynomiallyBounded B := by
    have h := PolynomiallyBounded.polynomial_eval PI
    unfold B
    fun_prop
  obtain ⟨Q, hQ⟩ := hB.exists_polynomial_le
  refine ⟨T, S, P.comp Q, hRead, fun b sk hsk => ?_⟩
  let n := (encClosedKeyParseInput (b, sk)).length + b
  have hi : (P2.readFrame sk).elim 0 (fun g => IT g.1 +
      (encSilentOption DescriptionHeader.enc (F.inspect g.1)).length) ≤ 2 * PI.eval n := by
    cases he : P2.readFrame sk with
    | none => exact Nat.zero_le _
    | some frame =>
      have h₁ : IT frame.1 ≤ PI.eval b := hIT b frame.1 (hsk frame he)
      have h₂ := machine_output_length hI frame.1
      have hm : PI.eval b ≤ PI.eval n := Polynomial.eval_mono PI (Nat.le_add_left _ _)
      simp only [Option.elim_some]
      omega
  have hl := hReadT (b, sk)
  rw [Polynomial.eval_comp]
  apply hl.trans
  apply Polynomial.eval_mono P
  apply Nat.le_trans _ (hQ n).2
  dsimp [B, n] at hi ⊢
  omega

theorem readFrame_supported (F : ActionFamily) (p : Params) {keys : P2.QuantumKeys}
    (hkeys : keys ∈ (ProbComp.eval (closedKeyGen F p)).support) :
    ∀ frame, P2.readFrame keys.secretKey = some frame → F.ValidWord p.b frame.1 := by
  rcases supportedClosedSecretKey_shape F p hkeys with ⟨he, _⟩ | ⟨D, tape, secret, hD, _, he, _⟩
  · simp only [he, reduceCtorEq, false_implies, implies_true]
  · intro frame hframe
    rw [he] at hframe
    cases hframe
    exact (F.descriptionSupport p.b D.pp).mpr ⟨D, hD⟩

theorem closedDec_whole_clock (F : ActionFamily) :
    ∃ (T S : ClosedDecInput → ℕ) (P : Polynomial ℕ),
      ComputableInO (closedScheme F).decryptOn encClosedDecInput encBool T S ∧
      ∀ x, (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1 →
        T x ≤ P.eval (encClosedDecInput x).length := by
  obtain ⟨PC, TC, SC, hC, hTC⟩ := F.cohTime
  obtain ⟨rT, rS, rP, hReady, hReadyTime⟩ := ready_inO F (machine_inO_of_time hC)
  obtain ⟨kT, kS, kP, hKey, hKeyTime⟩ := closedReadKey_clock F
  obtain ⟨pT, pS, hpT, _, hParse⟩ := parseInput_polyTime.exists_computableInO
  obtain ⟨bT, bS, hbT, _, hCtx⟩ := decContext_polyTime.exists_computableInO
  have hState : ComputableInO (decState F) encClosedDecInput encDecState
      (fun x => bT x + (pT x + kT (parseInput x))) (fun x => bS x + (pS x + kS (parseInput x))) :=
    hCtx.prod (hKey.comp hParse)
  have hNone : ComputableInO (fun _ : ClosedDecContext => false) encClosedDecContext encBool
      (fun x => (encClosedDecContext x).length) (fun x => (encClosedDecContext x).length) :=
    (ComputableInDegree.const _).inO_one
  have hMachine := (ComputableInO.optionElimSnd hNone hReady).comp hState
  let X := {x : ClosedDecInput // (closedScheme F).SupportedKey x.1 () P2.QuantumKeys.secretKey x.2.1}
  let size (a : X) := (encClosedDecInput a.1).length
  have hLam : PolyBounded size (fun a => a.1.1) := PolyBounded.self.mono fun a => by
    simp only [size, encClosedDecInput, length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hB : PolyBounded size (fun a => (G.params a.1.1).b) :=
    (PolyBounded.of_polynomiallyBounded id Lib.GSetup.params_b_polynomiallyBounded).comp hLam
  have hKT : PolyBounded size (fun a => kT (parseInput a.1)) := by
    have hWidth := inO_output_polyBounded hParse (hpT.comp PolyBounded.self : PolyBounded size (fun a => pT a.1))
    refine ((PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval kP)).comp
      (hWidth.add hB)).mono ?_
    intro a
    obtain ⟨keys, hk, hkey⟩ := a.2
    exact hKeyTime _ _ (hkey ▸ readFrame_supported F (G.params a.1.1) hk)
  have hStateT := (hbT.comp PolyBounded.self).add ((hpT.comp PolyBounded.self).add hKT)
  have hStateL := inO_output_polyBounded hState hStateT
  have hCtxL := inO_output_polyBounded hCtx (hbT.comp PolyBounded.self : PolyBounded size (fun a => bT a.1))
  let Y := {a : X // ∃ fields, parsedDecKey F a.1 = some fields}
  let size' (a : Y) := size a.1
  let ready (a : Y) : ClosedDecReady := (decContext a.1.1, a.2.choose)
  have hReadyEq (a : Y) : parsedDecKey F a.1.1 = some (ready a).2 := a.2.choose_spec
  have hReadyL : PolyBounded size' (fun a => (encClosedDecReady (ready a)).length) := by
    refine (hStateL.comp (g := fun a : Y => a.1) PolyBounded.self).mono ?_
    intro a
    have he : decState F a.1.1 = (decContext a.1.1, some (ready a).2) :=
      Prod.ext rfl (hReadyEq a)
    change (encClosedDecReady (ready a)).length ≤ (encDecState (decState F a.1.1)).length
    rw [he]
    change (encClosedDecReady (decContext a.1.1, (ready a).2)).length ≤ _
    simp only [encClosedDecReady, encDecState, encOpenClosedKey, encClosedDecFields,
      length_encProd, encSilentOption_some, List.length_cons]
    omega
  have hCClock : PolyBounded size' (fun a => TC (decCohInput (ready a))) := by
    refine (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval PC) |>.comp
      (hB.comp (g := fun a : Y => a.1) PolyBounded.self)).mono ?_
    intro a
    obtain ⟨keys, hk, hkey⟩ := a.1.2
    have hread := hReadyEq a
    change readClosedKey F (G.params a.1.1.1).b a.1.1.2.1 = some (ready a).2 at hread
    rw [← hkey] at hread
    rcases supportedClosedSecretKey_shape F (G.params a.1.1.1) hk with ⟨_, he⟩ |
      ⟨D, tape, secret, hD, ht, _, he⟩
    · rw [he] at hread
      contradiction
    · rw [he] at hread
      have hFields := Option.some.inj hread
      have hfull : ready a =
          (((G.params a.1.1.1).b, (G.params a.1.1.1).nu, a.1.1.2.2),
            D.pp, Lib.GCycle.cycleDescriptionHeader F D,
            tape ++ writeBits (G.params a.1.1.1).b secret) :=
        Prod.ext rfl hFields.symm
      rw [hfull, decCohInput_supported F (G.params a.1.1.1) D tape secret ht]
      exact hTC _ _ ⟨(F.descriptionSupport _ _).mpr ⟨D, hD⟩, ht⟩
  have hCWidth : PolyBounded size' (fun a =>
      (ReversibleCircuit.enc (F.coh (decCohInput (ready a)))).length) :=
    hCClock.mono fun a => machine_output_length hC (decCohInput (ready a))
  have hReadyTime' : PolyBounded size' (fun a => rT (ready a)) := by
    refine ((PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval rP)).comp
      (hReadyL.add (hCClock.add hCWidth))).mono ?_
    intro a
    exact (hReadyTime (ready a)).trans (Polynomial.eval_mono rP (Nat.add_le_add_left
      (by split <;> omega) _))
  obtain ⟨c, d, hd⟩ := hReadyTime'.exists_le
  have hCase : PolyBounded size (fun a : X => (parsedDecKey F a.1).elim
      (encClosedDecContext (decContext a.1)).length (fun fields => rT (decContext a.1, fields))) := by
    refine (hCtxL.add (PolyBounded.of_forall_le c d (u := fun a : X => c * (size a + 1) ^ d)
      (fun _ => le_rfl))).mono ?_
    intro a
    cases h : parsedDecKey F a.1 with
    | none => exact Nat.le_add_right _ _
    | some fields =>
      let y : Y := ⟨a, fields, h⟩
      have he : ready y = (decContext a.1, fields) :=
        Prod.ext rfl (Option.some.inj ((hReadyEq y).symm.trans h))
      have hy := hd y
      rw [he] at hy
      exact hy.trans (Nat.le_add_left _ _)
  obtain ⟨bound, hb, hclock⟩ := hStateT.add (hStateL.add hCase)
  obtain ⟨P, hP⟩ := hb.exists_polynomial_le
  refine ⟨_, _, P, hMachine.of_enc_eq (fun x => congrArg encBool ?_), fun x hx =>
    (hclock (⟨x, hx⟩ : X)).trans (hP (encClosedDecInput x).length).2⟩
  change closedDec F (G.params x.1) x.2.1 x.2.2 = (parsedDecKey F x).elim false
    (fun fields => closedDecReady F (decContext x, fields))
  cases he : parsedDecKey F x with
  | none =>
    have hRead : readClosedKey F (G.params x.1).b x.2.1 = none := he
    simp only [closedDec, hRead, Option.elim_none]
  | some fields => exact (closedDecReady_eq F (G.params x.1) x.2.1 x.2.2 fields he).symm

end LevelledHE.Lib.GClosed
end
