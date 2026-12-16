module

public import LevelledHE.Lib.GClosed.DecData
public import LevelledHE.Lib.GSetupAlt.ParameterMachine
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Cases
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

@[expose] public section

namespace LevelledHE.Lib.GClosed

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (encProd encNat encBool length_encProd)

def HeaderWellSized (b : ℕ) (desc : DescriptionHeader) : Prop :=
  2 ^ (b - 1) ≤ desc.order ∧ desc.order < 2 ^ b ∧ desc.baseWord.length = desc.pointBits

instance (b : ℕ) (desc : DescriptionHeader) : Decidable (HeaderWellSized b desc) :=
  inferInstanceAs (Decidable (2 ^ (b - 1) ≤ desc.order ∧ desc.order < 2 ^ b ∧
    desc.baseWord.length = desc.pointBits))

theorem headerFields_polyTime :
    ComputableInPolyTime (fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
      DescriptionHeader.enc (encProd encNat (encProd encNat (encProd encBits encNat))) :=
  .of_eq fun _ => rfl

theorem headerWellSized_polyTime :
    ComputableInPolyTime (fun x : ℕ × DescriptionHeader => decide (HeaderWellSized x.1 x.2))
      (encProd encUnary DescriptionHeader.enc) encBool := by
  have hb := fst encUnary DescriptionHeader.enc
  have hh := headerFields_polyTime.comp (snd encUnary DescriptionHeader.enc)
  have hlow := binary_le' (binary_two_pow.comp (unary_sub' hb (const 1))) hh.fst'
  have hhigh := binary_lt' hh.fst' (binary_two_pow.comp hb)
  have hwidth := (unary_to_binary.comp (length_bits.comp hh.snd'.snd'.fst')).decide_eq' hh.snd'.fst'
  refine (hlow.decide_and (hhigh.decide_and hwidth)).of_enc_eq fun x => congrArg encBool ?_
  simp only [Function.comp_apply, HeaderWellSized]
  by_cases h₁ : 2 ^ (x.1 - 1) ≤ x.2.order <;>
    by_cases h₂ : x.2.order < 2 ^ x.1 <;> simp [h₁, h₂]

def acceptHeader (x : ℕ × Option DescriptionHeader) : Option DescriptionHeader :=
  x.2.filter (fun desc => decide (HeaderWellSized x.1 desc))

theorem acceptHeader_polyTime :
    ComputableInPolyTime acceptHeader (encProd encUnary (encSilentOption DescriptionHeader.enc))
      (encSilentOption DescriptionHeader.enc) := by
  have hb := fst encUnary (encSilentOption DescriptionHeader.enc)
  have hh := snd encUnary (encSilentOption DescriptionHeader.enc)
  have hhas := (ComputableInDegree.isSome DescriptionHeader.enc).computableInPolyTime.comp hh
  have hvalue := optionGetDWithInput hh (const ⟨0, 0, [], 0⟩)
  have hcheck := bool_and.comp (hhas.prod (headerWellSized_polyTime.comp (hb.prod hvalue)))
  refine (ite' hcheck hh (const none)).of_enc_eq fun x => congrArg (encSilentOption DescriptionHeader.enc) ?_
  rcases x with ⟨b, _ | desc⟩
  · rfl
  · by_cases h : HeaderWellSized b desc
    · simp [acceptHeader, Option.filter, h]
    · simp [acceptHeader, Option.filter, h]

theorem closedHeader_eq_accept (F : ActionFamily) (b : ℕ) (pp : List Bool) :
    closedHeader F b pp = acceptHeader (b, F.inspect pp) := by
  unfold closedHeader acceptHeader
  cases F.inspect pp with
  | none => rfl
  | some desc =>
    by_cases h : 2 ^ (b - 1) ≤ desc.order ∧ desc.order < 2 ^ b ∧
        desc.baseWord.length = desc.pointBits <;> simp [Option.filter, HeaderWellSized, h]

abbrev ClosedKeyFrame := List Bool × List Bool
abbrev encClosedKeyFrame : ClosedKeyFrame ↪ List Bool := encProd encBits encBits

abbrev OpenClosedKey := Option (List Bool × DescriptionHeader × List Bool)
abbrev encOpenClosedKey : OpenClosedKey ↪ List Bool :=
  encSilentOption (encProd encBits (encProd DescriptionHeader.enc encBits))

abbrev encClosedKeyParseInput : (ℕ × List Bool) ↪ List Bool := encProd encUnary encBits

private abbrev InspectedKeyFrame := (ℕ × ClosedKeyFrame) × Option DescriptionHeader

private def finishKeyFrame (x : InspectedKeyFrame) : OpenClosedKey :=
  (acceptHeader (x.1.1, x.2)).map fun desc => (x.1.2.1, desc, x.1.2.2)

private abbrev encFinishKeyFrame : InspectedKeyFrame ↪ List Bool :=
  encProd (encProd encUnary encClosedKeyFrame) (encSilentOption DescriptionHeader.enc)

private theorem finishKeyFrame_polyTime :
    ComputableInPolyTime finishKeyFrame encFinishKeyFrame encOpenClosedKey := by
  let e := encFinishKeyFrame
  let tail := encProd encBits (encProd DescriptionHeader.enc encBits)
  have hIn : ComputableInPolyTime (id : InspectedKeyFrame → InspectedKeyFrame) e e := id'
  have hHdr := acceptHeader_polyTime.comp (hIn.fst'.fst'.prod hIn.snd')
  have hKeep : ComputableInPolyTime
      (fun p : InspectedKeyFrame × DescriptionHeader =>
        some (p.1.1.2.1, p.2, p.1.1.2.2)) (encProd e DescriptionHeader.enc) (encSilentOption tail) :=
    (optionSome tail).comp ((fst e DescriptionHeader.enc).fst'.snd'.fst'.prod
      ((snd e DescriptionHeader.enc).prod (fst e DescriptionHeader.enc).fst'.snd'.snd'))
  refine (optionElimWithInput
    (body := fun x desc => some (x.1.2.1, desc, x.1.2.2)) hHdr (const none) hKeep).of_enc_eq ?_
  intro x
  unfold finishKeyFrame
  simp only [Function.comp_apply, id_eq]
  cases acceptHeader (x.1.1, x.2) <;> rfl

private abbrev prepKeyFrame (x : ℕ × List Bool) : ℕ × Option ClosedKeyFrame :=
  (x.1, P2.readFrame x.2)

private abbrev encPrepKeyFrame : (ℕ × Option ClosedKeyFrame) ↪ List Bool :=
  encProd encUnary (encSilentOption encClosedKeyFrame)

private theorem prepKeyFrame_polyTime :
    ComputableInPolyTime prepKeyFrame encClosedKeyParseInput encPrepKeyFrame :=
  (fst encUnary encBits).prod (readFrame_polyTime.comp (snd encUnary encBits))

private theorem prepKeyFrame_length (x : ℕ × List Bool) :
    (encPrepKeyFrame (prepKeyFrame x)).length ≤ (encClosedKeyParseInput x).length + 2 := by
  rcases x with ⟨b, word⟩
  cases h : P2.readFrame word with
  | none => simp [prepKeyFrame, encPrepKeyFrame, encClosedKeyParseInput, h]; omega
  | some data =>
    obtain ⟨pp, fields⟩ := data
    have hshape : word = Encoding.delimit pp ++ fields := by
      have he := readFrame_none_or_canonical word
      split at he
      · rename_i hw
        rw [h] at he
        cases he
        exact hw.symm
      · rw [h] at he
        contradiction
    subst word
    simp [prepKeyFrame, encPrepKeyFrame, encClosedKeyParseInput, encClosedKeyFrame,
      Lib.GCycle.readFrame_delimit_append]
    omega

theorem readClosedKey_inO (F : ActionFamily) {IT IS : List Bool → ℕ}
    (hInspect : ComputableInO F.inspect encBits (encSilentOption DescriptionHeader.enc) IT IS) :
    ∃ (T S : ℕ × List Bool → ℕ) (P : Polynomial ℕ),
      ComputableInO (fun x => readClosedKey F x.1 x.2) encClosedKeyParseInput encOpenClosedKey T S ∧
      ∀ x, T x ≤ P.eval ((encClosedKeyParseInput x).length + (P2.readFrame x.2).elim 0
        (fun g => IT g.1 + (encSilentOption DescriptionHeader.enc (F.inspect g.1)).length)) := by
  obtain ⟨T₀, S₀, ht₀, _, prep⟩ := prepKeyFrame_polyTime.exists_computableInO
  obtain ⟨T₁, S₁, ht₁, _, finish⟩ := finishKeyFrame_polyTime.exists_computableInO
  let e := encProd encUnary encClosedKeyFrame
  let getPP : ℕ × ClosedKeyFrame → List Bool := fun x => x.2.1
  have getPP' : ComputableInPolyTime getPP e encBits := (snd encUnary encClosedKeyFrame).fst'
  obtain ⟨T₂, S₂, ht₂, _, pp⟩ := getPP'.exists_computableInO
  let V (x : ℕ × ClosedKeyFrame) := (x, F.inspect (getPP x))
  have hV : ComputableInO V e encFinishKeyFrame
      (fun x => (e x).length + (T₂ x + IT (getPP x)))
      (fun x => (e x).length + (S₂ x + IS (getPP x))) :=
    (ComputableInO.id' (encMid := e)).prod (hInspect.comp pp)
  have hgo := finish.comp hV
  have hnone : ComputableInO (fun _ : ℕ => (none : OpenClosedKey)) encUnary encOpenClosedKey
      (fun b => (encUnary b).length) (fun b => (encUnary b).length) :=
    (ComputableInDegree.const _).inO_one
  have hre := (ComputableInO.optionElimSnd hnone hgo).comp prep
  let size (x : ℕ × List Bool) : ℕ := (encClosedKeyParseInput x).length +
    (P2.readFrame x.2).elim 0 (fun g => IT g.1 + (encSilentOption DescriptionHeader.enc (F.inspect g.1)).length)
  have hsize (x : ℕ × List Bool) : (encClosedKeyParseInput x).length ≤ size x :=
    Nat.le_add_right _ _
  have plen : PolyBounded size (fun x => (encPrepKeyFrame (prepKeyFrame x)).length) :=
    (PolyBounded.self.add (PolyBounded.const 2)).mono fun x => (prepKeyFrame_length x).trans
      (Nat.add_le_add_right (hsize x) _)
  have hSome (x : ℕ × List Bool) (v : ClosedKeyFrame) (hv : P2.readFrame x.2 = some v) :
      (e (x.1, v)).length ≤ (encPrepKeyFrame (prepKeyFrame x)).length := by
    simp [e, encPrepKeyFrame, prepKeyFrame, hv]
  have hC : PolyBounded size (fun x => (P2.readFrame x.2).elim (encUnary x.1).length fun v =>
      (e (x.1, v)).length + (T₂ (x.1, v) + IT v.1) + T₁ (V (x.1, v))) := by
    let X := {x : ℕ × List Bool // ∃ v, P2.readFrame x.2 = some v}
    let size' (x : X) := size x.1
    let frame (x : X) : ℕ × ClosedKeyFrame := (x.1.1, x.2.choose)
    have hframe (x : X) : P2.readFrame x.1.2 = some (frame x).2 := x.2.choose_spec
    have hRead : PolyBounded size' (fun x => (e (frame x)).length) :=
      (plen.comp (g := fun x : X => x.1) PolyBounded.self).mono
        fun x => hSome x.1 (frame x).2 (hframe x)
    have hIT : PolyBounded size' (fun x => IT (getPP (frame x))) :=
      PolyBounded.self.mono fun x => by
        have h := Nat.le_add_left (IT (getPP (frame x)) +
          (encSilentOption DescriptionHeader.enc (F.inspect (getPP (frame x)))).length)
          (encClosedKeyParseInput x.1).length
        simpa only [size', size, hframe x, Option.elim_some, getPP] using
          (Nat.le_add_right ..).trans h
    have hILen : PolyBounded size' (fun x =>
        (encSilentOption DescriptionHeader.enc (F.inspect (getPP (frame x)))).length) :=
      PolyBounded.self.mono fun x => by
        have h := Nat.le_add_left (IT (getPP (frame x)) +
          (encSilentOption DescriptionHeader.enc (F.inspect (getPP (frame x)))).length)
          (encClosedKeyParseInput x.1).length
        simpa only [size', size, hframe x, Option.elim_some, getPP] using
          (Nat.le_add_left ..).trans h
    have hVLen : PolyBounded size' (fun x => (encFinishKeyFrame (V (frame x))).length) := by
      refine (((PolyBounded.const 2).mul hRead).add (hILen.add (PolyBounded.const 1))).mono ?_
      intro x
      simp only [encFinishKeyFrame, V, e, encClosedKeyFrame, length_encProd]
      omega
    obtain ⟨c, d, hB⟩ := (hRead.add ((ht₂.comp hRead).add hIT) |>.add (ht₁.comp hVLen)).exists_le
    refine PolyBounded.of_forall_le (c + 1) (max 1 d) fun x => ?_
    cases hx : P2.readFrame x.2 with
    | none =>
      have hh : (encUnary x.1).length ≤ size x := by
        refine Nat.le_trans ?_ (hsize x)
        simp only [encClosedKeyParseInput, length_encProd]
        omega
      have hp : size x + 1 ≤ (size x + 1) ^ max 1 d := by
        simpa only [pow_one] using
          Nat.pow_le_pow_right (by omega : 0 < size x + 1) (le_max_left 1 d)
      simp only [Option.elim_none]
      exact hh.trans (Nat.le_succ _ |>.trans (hp.trans (Nat.le_mul_of_pos_left _ (by omega))))
    | some v =>
      let q : X := ⟨x, v, hx⟩
      have hEq : (frame q).2 = v := Option.some.inj ((hframe q).symm.trans hx)
      have hq : frame q = (x.1, v) := Prod.ext rfl hEq
      have hb := hB q
      simpa only [hx, Option.elim_some, hq, getPP, size', q] using
        hb.trans (Nat.mul_le_mul (Nat.le_succ c)
          (Nat.pow_le_pow_right (by omega : 0 < size x + 1) (le_max_right 1 d)))
  have hT : PolyBounded size _ := ((ht₀.comp (PolyBounded.self.mono hsize)).add plen).add hC
  obtain ⟨bound, hbound, hbClock⟩ := hT
  obtain ⟨P, hP⟩ := hbound.exists_polynomial_le
  refine ⟨_, _, P, hre.of_enc_eq (fun x => congrArg encOpenClosedKey ?_),
    fun x => by simpa only [prepKeyFrame, encPrepKeyFrame, getPP, size, Nat.add_assoc] using
      (hbClock x).trans (hP (size x)).2⟩
  simp only [readClosedKey, Function.comp_apply]
  rcases P2.readFrame x.2 with _ | ⟨pp, fields⟩
  · rfl
  · simp only [V, getPP, Option.elim_some, finishKeyFrame, closedHeader_eq_accept]
    change ((acceptHeader (x.1, F.inspect pp)).bind (fun desc => some (pp, desc, fields))) = _
    cases acceptHeader (x.1, F.inspect pp) <;> rfl

end LevelledHE.Lib.GClosed
end
