module

public import LevelledHE.Statements.lem_mask_hybrid
public import LevelledHE.Statements.lem_prefix
public import LevelledHE.Sanity.Hybrids
public import CslibFrontier.Probability.Uniform
public import CslibFrontier.Computability.Probabilistic.PPT.Capture
public import CslibFrontier.Computability.Probabilistic.PPT.Extension
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Probability.PMF.Uniform
public import CslibFrontier.Tactic.PolyTime

/-! A prefix distinguisher for a mask test with simulated auxiliary data. -/

@[expose] public section

namespace LevelledHE.Lib.Reductions

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open ComputableInPolyTime
open scoped Matrix NNReal

private abbrev MaskAdvice := ℕ × ℕ × List Bool × List Bool

/-- The modulus, the unary number of rows to keep, and the two original advice words. -/
abbrev encMaskReductionAdvice : (ℕ × ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encNat (encProd encUnary (encProd encBits encBits))

private abbrev MaskChallenge := List (List ℤ) × List ℤ

private abbrev encMaskChallenge : MaskChallenge ↪ List Bool :=
  encProd (encList (encList encIntBin)) (encList encIntBin)

private abbrev MaskReductionInput := (ℕ × MaskAdvice) × MaskChallenge

private abbrev encMaskReductionInput : MaskReductionInput ↪ List Bool :=
  encProd (encProd encUnary encMaskReductionAdvice) encMaskChallenge

private abbrev MaskPrograms := (ℕ × List Bool) × List Bool

private abbrev ShiftInput := (ℕ × ℕ) × (List ℤ × List ℕ)

private abbrev encShiftInput : ShiftInput ↪ List Bool :=
  encProd (encProd encNat encUnary) (encProd (encList encIntBin) (encList encNat))

private def maskShift (p : ShiftInput) : List ℤ :=
  ((p.2.1.take p.1.2).zip (p.2.2 ++ List.replicate p.1.2 0)).map fun y =>
    (((y.1.natAbs + y.2) % p.1.1 : ℕ) : ℤ)

private theorem intMagnitude_polyTime : ComputableInPolyTime Int.natAbs encIntBin encNat :=
  (ComputableInPolyTime.bitsTail.comp
    (show ComputableInPolyTime encIntBin encIntBin encBits from .of_eq fun _ => rfl)).of_enc_eq
      fun x => by simp

private theorem natToInt_polyTime : ComputableInPolyTime (fun n : ℕ => (n : ℤ)) encNat encIntBin :=
  (ComputableInPolyTime.bitsCons (.const false) ComputableInPolyTime.natBits).of_enc_eq
    fun _ => by simp

private theorem maskShift_polyTime : ComputableInPolyTime maskShift encShiftInput (encList encIntBin) := by
  have hk : ComputableInPolyTime (fun p : ShiftInput => p.1.2) encShiftInput encUnary := by polytime
  have hy : ComputableInPolyTime (fun p : ShiftInput => p.2.1) encShiftInput (encList encIntBin) := by polytime
  have hx : ComputableInPolyTime (fun p : ShiftInput => p.2.2) encShiftInput (encList encNat) := by polytime
  have hr : ComputableInPolyTime (fun p : ShiftInput => p.1.1) encShiftInput encNat := by polytime
  have hp := (listAppend encNat).comp (hx.prod (replicate hk (.const 0)))
  have hz := (zip encIntBin encNat).comp ((listTakeWithInput hy hk).prod hp)
  let ei := encProd encNat (encProd encIntBin encNat)
  have hvalue : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ =>
      (p.2.1.natAbs + p.2.2) % p.1) ei encNat := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℤ × ℕ => p.2.1.natAbs) ei encNat :=
      intMagnitude_polyTime.comp (by polytime)
    polytime
  exact mapWith (natToInt_polyTime.comp hvalue) hr hz

private def maskReduction
    (Sim : MaskPrograms → ProbComp (List Bool × List ℕ))
    (A : MaskPrograms → ProbComp Bool) (p : MaskReductionInput) : ProbComp Bool := do
  let out ← Sim ((p.1.1, p.1.2.2.2.1), [])
  let rows := p.2.1.take p.1.2.2.1
  let values := maskShift ((p.1.2.1, p.1.2.2.1), (p.2.2, out.2))
  A ((p.1.1, p.1.2.2.2.2), encProd encBits encMaskChallenge (out.1, rows, values))

private theorem maskReduction_ppt
    {Sim : MaskPrograms → ProbComp (List Bool × List ℕ)}
    {A : MaskPrograms → ProbComp Bool}
    (hSim : IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) Sim)
    (hA : IsPPTOn encAdvisedInput encBool A) :
    IsPPTOn encMaskReductionInput encBool (maskReduction Sim A) := by
  let encSetup := encProd encUnary encMaskReductionAdvice
  let encAdvicePair := encProd encBits encBits
  let encTail := encProd encUnary encAdvicePair
  have hsetup := fst encSetup encMaskChallenge
  have hparam := (fst encUnary encMaskReductionAdvice).comp hsetup
  have hadvices := (snd encUnary encMaskReductionAdvice).comp hsetup
  have hprime := (fst encNat encTail).comp hadvices
  have htail := (snd encNat encTail).comp hadvices
  have hcount := (fst encUnary encAdvicePair).comp htail
  have hpair := (snd encUnary encAdvicePair).comp htail
  have hsimAdvice := (fst encBits encBits).comp hpair
  have htestAdvice := (snd encBits encBits).comp hpair
  have hs := hSim.preprocess ((hparam.prod hsimAdvice).prod (.const ([] : List Bool)))
  let encSimOut := encProd encBits (encList encNat)
  let ei := encProd encMaskReductionInput encSimOut
  let pack := fun p : MaskReductionInput × (List Bool × List ℕ) =>
    ((p.1.1.2.1, p.1.1.2.2.1), (p.1.2.2, p.2.2))
  have harg := fst encMaskReductionInput encSimOut
  have hout := snd encMaskReductionInput encSimOut
  have hchallenge := (snd encSetup encMaskChallenge).comp harg
  have hmatrix := (fst (encList (encList encIntBin)) (encList encIntBin)).comp hchallenge
  have hvector := (snd (encList (encList encIntBin)) (encList encIntBin)).comp hchallenge
  have hparVec := ((hprime.comp harg).prod (hcount.comp harg)).prod
    (hvector.prod ((snd encBits (encList encNat)).comp hout))
  have hpack : ComputableInPolyTime pack ei encShiftInput := hparVec
  have hv : ComputableInPolyTime (fun p => maskShift (pack p)) ei (encList encIntBin) :=
    maskShift_polyTime.comp hpack
  have hm := listTakeWithInput hmatrix (hcount.comp harg)
  have haux := (fst encBits (encList encNat)).comp hout
  have htest := ((hparam.comp harg).prod (htestAdvice.comp harg)).prod
    (haux.prod (hm.prod hv)).encoding_comp
  have ha := hA.preprocess htest
  exact hs.bind_with (second := fun p out =>
    A ((p.1.1, p.1.2.2.2.2), encProd encBits encMaskChallenge
      (out.1, p.2.1.take p.1.2.2.1, maskShift (pack (p, out))))) ha

private theorem take_ofFn_prefix {α : Type} {k l : ℕ} (h : k ≤ l) (v : Fin l → α) :
    (List.ofFn v).take k = List.ofFn (fun i : Fin k => v (Fin.castLE h i)) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hi'
    simp

private theorem getElem_append_zeros (xs : List ℕ) {k i : ℕ} (hi : i < k) :
    (xs ++ List.replicate k 0)[i]'(by simp; omega) = xs.getD i 0 := by
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h, List.getD_eq_getElem xs 0 h]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getD_eq_default xs 0 (Nat.le_of_not_gt h)]

private theorem maskShift_ofFn {r k l : ℕ} [NeZero r] (h : k ≤ l)
    (v : Fin l → ZMod r) (xs : List ℕ) :
    maskShift ((r, k), (List.ofFn fun i => (ZMod.cast (v i) : ℤ), xs)) =
      List.ofFn (fun i : Fin k => (ZMod.cast (v (Fin.castLE h i) + vecOfList r k xs i) : ℤ)) := by
  unfold maskShift
  rw [take_ofFn_prefix h]
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hix : i < k := by simpa using hi'
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, ZMod.cast_eq_val,
      Int.natAbs_natCast, vecOfList, ZMod.val_add, ZMod.val_natCast]
    rw [getElem_append_zeros xs hix, Nat.add_mod_mod]

private def firstRows {α : Type} {k l : ℕ} (h : k ≤ l) (v : Fin l → α) : Fin k → α :=
  v ∘ Fin.castLEEmb h

private def firstRowsMatrix {α : Type} {k l d : ℕ} (h : k ≤ l)
    (B : Matrix (Fin l) (Fin d) α) : Matrix (Fin k) (Fin d) α :=
  firstRows h B

private theorem firstRows_mulVec {R : Type} [NonUnitalNonAssocSemiring R] {k l d : ℕ}
    (h : k ≤ l) (B : Matrix (Fin l) (Fin d) R) (f : Fin d → R) :
    firstRows h (B *ᵥ f) = firstRowsMatrix h B *ᵥ f := rfl

private theorem uniform_firstRows {α : Type} [Fintype α] [Nonempty α] {k l : ℕ} (h : k ≤ l) :
    (PMF.uniformOfFintype (Fin l → α)).map (firstRows h) = PMF.uniformOfFintype (Fin k → α) :=
  PMF.uniformOfFintype_pi_map_comp_embedding (Fin.castLEEmb h)

private theorem bind_move_third {α β γ ζ : Type} (p : PMF α) (q : PMF β) (s : PMF γ)
    (f : α → β → γ → PMF ζ) :
    (p.bind fun a => q.bind fun b => s.bind fun c => f a b c) =
      s.bind fun c => p.bind fun a => q.bind fun b => f a b c := by
  calc
    _ = p.bind (fun a => s.bind fun c => q.bind fun b => f a b c) := by
      congr 1
      funext a
      exact PMF.bind_comm _ _ _
    _ = _ := PMF.bind_comm _ _ _

private theorem maskReduction_atPrefixInput
    (Sim : MaskPrograms → ProbComp (List Bool × List ℕ))
    (A W : MaskPrograms → ProbComp Bool)
    (hW : ∀ p : MaskReductionInput, maskReduction Sim A p =
      W ((p.1.1, encMaskReductionAdvice p.1.2), encMaskChallenge p.2))
    {r k l d : ℕ} [NeZero r] (h : k ≤ l) (lam : ℕ) (simAdvice advice : List Bool)
    (B : Matrix (Fin l) (Fin d) (ZMod r)) (y : Fin l → ZMod r) :
    W ((lam, encMaskReductionAdvice (r, k, simAdvice, advice)), encPrefixInput r l d (B, y)) =
      (Sim ((lam, simAdvice), []) >>= fun out => A ((lam, advice),
        encMaskInput r k d (out.1, firstRowsMatrix h B, firstRows h y + vecOfList r k out.2))) := by
  let rows : List (List ℤ) := List.ofFn fun i => List.ofFn fun j => ZMod.cast (B i j)
  let values : List ℤ := List.ofFn fun i => ZMod.cast (y i)
  change W ((lam, encMaskReductionAdvice (r, k, simAdvice, advice)), encMaskChallenge (rows, values)) = _
  rw [← hW ((lam, (r, k, simAdvice, advice)), (rows, values))]
  simp only [maskReduction]
  congr 1
  funext out
  dsimp only [rows, values]
  rw [take_ofFn_prefix h, maskShift_ofFn h]
  rfl

private theorem maskReduction_games
    (Sim : MaskPrograms → ProbComp (List Bool × List ℕ))
    (A W : MaskPrograms → ProbComp Bool)
    (hW : ∀ p : MaskReductionInput, maskReduction Sim A p =
      W ((p.1.1, encMaskReductionAdvice p.1.2), encMaskChallenge p.2))
    (r n k : ℕ) [NeZero r] (h : k ≤ 2 * n + 1)
    (τ : ℝ) (lam : ℕ) (simAdvice advice : List Bool) :
    let sim := ProbComp.eval (Sim ((lam, simAdvice), []))
    let adv := fun x => A ((lam, advice), x)
    let red := fun x => W ((lam, encMaskReductionAdvice (r, k, simAdvice, advice)), x)
    (distinguishingGame (prefixRealWord r n τ) red =
      distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord r k (4 * n + 1) τ sim) adv) ∧
    (distinguishingGame (prefixRandomWord r n) red =
      distinguishingGame (maskRandomWord r k (4 * n + 1) sim) adv) := by
  dsimp only
  have htest := maskReduction_atPrefixInput Sim A W hW (r := r) (d := 4 * n + 1) h lam simAdvice advice
  have hmat : (PMF.uniformOfFintype (Matrix (Fin (2 * n + 1)) (Fin (4 * n + 1)) (ZMod r))).map
        (firstRowsMatrix h) =
      PMF.uniformOfFintype (Matrix (Fin k) (Fin (4 * n + 1)) (ZMod r)) :=
    uniform_firstRows (α := Fin (4 * n + 1) → ZMod r) h
  constructor
  · simp only [distinguishingGame_eq_bind, prefixRealWord, Sanity.Hybrids.uncappedMaskRealWord,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp_rw [htest, ProbComp.eval_bind, firstRows_mulVec]
    rw [bind_move_third]
    congr 1
    funext out
    rw [← hmat, PMF.bind_map]
    rfl
  · simp only [distinguishingGame_eq_bind, prefixRandomWord, maskRandomWord,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    simp_rw [htest, ProbComp.eval_bind]
    rw [bind_move_third]
    congr 1
    funext out
    rw [← hmat, PMF.bind_map]
    congr 1
    funext B
    let x := vecOfList r k out.2
    let f := fun u => ProbComp.eval (A ((lam, advice), encMaskInput r k (4 * n + 1) (out.1, firstRowsMatrix h B, u)))
    calc
      _ = ((PMF.uniformOfFintype (Fin (2 * n + 1) → ZMod r)).map (firstRows h)).bind
          (fun u => f (u + x)) := by rw [PMF.bind_map]; rfl
      _ = (PMF.uniformOfFintype (Fin k → ZMod r)).bind (fun u => f (u + x)) := by
          rw [uniform_firstRows h]
      _ = _ := PMF.uniformOfFintype_bind_add_right x f

/-- One strict-PPT prefix test realizes the uncapped mask games at every formatted input size. -/
theorem exists_maskReduction
    {Sim : (ℕ × List Bool) × List Bool → ProbComp (List Bool × List ℕ)}
    {A : (ℕ × List Bool) × List Bool → ProbComp Bool}
    (hSim : IsPPTOn encAdvisedInput (encProd encBits (encList encNat)) Sim)
    (hA : IsPPTOn encAdvisedInput encBool A) :
    ∃ W : (ℕ × List Bool) × List Bool → ProbComp Bool, IsPPTOn encAdvisedInput encBool W ∧
    ∀ (r n k : ℕ) [NeZero r], k ≤ 2 * n + 1 → ∀ (τ : ℝ) (lam : ℕ) (simAdvice advice : List Bool),
      let sim := ProbComp.eval (Sim ((lam, simAdvice), []))
      let adv := fun x => A ((lam, advice), x)
      let red := fun x => W ((lam, encMaskReductionAdvice (r, k, simAdvice, advice)), x)
      (distinguishingGame (prefixRealWord r n τ) red =
        distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord r k (4 * n + 1) τ sim) adv) ∧
      (distinguishingGame (prefixRandomWord r n) red =
        distinguishingGame (maskRandomWord r k (4 * n + 1) sim) adv) := by
  obtain ⟨W, hW, hgames⟩ :=
    (maskReduction_ppt hSim hA).exists_bool_factor (words := encAdvisedInput)
      (toWords := fun p => ((p.1.1, encMaskReductionAdvice p.1.2), encMaskChallenge p.2)) fun _ => rfl
  exact ⟨W, hW, maskReduction_games Sim A W hgames⟩

/-- Capping the mask can change the acceptance probability only on the weight-tail event. -/
theorem maskCapping_advantage_le (r k d w : ℕ) [NeZero r] (τ : ℝ)
    (sim : PMF (List Bool × List ℕ)) (adv : List Bool → ProbComp Bool) :
    (Game.advantage (distinguishingGame (maskRealWord r k d τ w sim) adv)
      (distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord r k d τ sim) adv) : ℝ) ≤
      Pr[replacementNoiseVec r τ d, {f | w < hammingNorm f}] := by
  classical
  let p := replacementNoiseVec r τ d
  let cap := fun f : Fin d → ZMod r => if hammingNorm f ≤ w then f else 0
  let reply := fun (out : List Bool × List ℕ) (A : Matrix (Fin k) (Fin d) (ZMod r)) (f : Fin d → ZMod r) =>
    ProbComp.eval (adv (encMaskInput r k d (out.1, A, A *ᵥ f + vecOfList r k out.2)))
  let g := fun f => sim.bind fun out =>
    (PMF.uniformOfFintype (Matrix (Fin k) (Fin d) (ZMod r))).bind fun A => reply out A f
  have huncap : distinguishingGame (Sanity.Hybrids.uncappedMaskRealWord r k d τ sim) adv =
      p.bind g := by
    simp only [distinguishingGame_eq_bind, Sanity.Hybrids.uncappedMaskRealWord,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact bind_move_third _ _ _ _
  have hcap : distinguishingGame (maskRealWord r k d τ w sim) adv = p.bind (g ∘ cap) := by
    simp only [distinguishingGame_eq_bind, maskRealWord, cappedMask, PMF.monad_bind_eq_bind,
      PMF.bind_bind, PMF.map_comp, PMF.bind_map, Function.comp_def]
    exact bind_move_third _ _ _ _
  rw [hcap, huncap]
  let bad := fun f : Fin d → ZMod r => decide (w < hammingNorm f)
  have hb := Game.advantage_bind_le_succProbability_bind p (g ∘ cap) g
    (fun f => PMF.pure (bad f)) fun f => by
      by_cases h : hammingNorm f ≤ w
      · simp [bad, cap, h]
      · have h' : w < hammingNorm f := Nat.lt_of_not_ge h
        simp only [bad, h', decide_true, PMF.pure_apply_self]
        exact ⟨(PMF.coe_le_one _ _).trans (le_add_self), (PMF.coe_le_one _ _).trans (le_add_self)⟩
  have hprob : (Game.succProbability (p.bind fun f => PMF.pure (bad f)) : ℝ) =
      Pr[p, {f | w < hammingNorm f}] := by
    rw [Game.coe_succProbability]
    change ((p.map bad) true).toReal = _
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2
    ext f
    simp [bad]
  exact (NNReal.coe_le_coe.mpr hb).trans_eq hprob

end LevelledHE.Lib.Reductions

end
