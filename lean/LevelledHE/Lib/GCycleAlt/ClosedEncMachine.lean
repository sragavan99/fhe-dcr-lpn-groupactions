module

public import LevelledHE.Lib.GCycle.InverseCircuit
public import LevelledHE.Lib.Efficiency.Enc
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum

public import LevelledHE.Lib.GClosed.DecData
public import LevelledHE.Lib.GSetup.Actor
public import LevelledHE.Lib.GSetupAlt.ParameterMachine
public import LevelledHE.Lib.EfficiencyAlt.EvalScheduleTidyPoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import Cslib.Foundations.Data.Polynomial.Monotone

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt

open G Cslib Cslib.Probability
open Turing.MultiTapeTM ComputableInPolyTime
open P2 (QWord splitWord coherentBasisEquiv)

private def toggleWire (word : List Bool) (target : ℕ) (active : Bool) : List Bool :=
  word.set target (word[target]?.getD false ^^ active)

private def runGateWord (word : List Bool) : ReversibleGate → List Bool
  | .flip target => toggleWire word target true
  | .cnot control target => toggleWire word target (word[control]?.getD false)
  | .toffoli a b target => toggleWire word target (word[a]?.getD false && word[b]?.getD false)

private theorem getWire_pt {X : Type} {enc : X ↪ List Bool}
    {word : X → List Bool} {idx : X → ℕ}
    (hw : ComputableInPolyTime word enc encBits) (hi : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x => (word x)[idx x]?.getD false) enc encBool := by
  have hread := (bitsGetD false).comp (hw.prod (binary_min_unary' (length_bits.comp hw) hi))
  refine hread.of_enc_eq fun x => ?_
  change encBool ((word x)[idx x]?.getD false) =
    encBool ((word x).getD (min (word x).length (idx x)) false)
  by_cases h : idx x < (word x).length
  · simp [List.getD_eq_getElem?_getD, Nat.min_eq_right h.le]
  · have hn := Nat.le_of_not_gt h
    simp [List.getD_eq_getElem?_getD, Nat.min_eq_left hn, List.getElem?_eq_none hn]

private theorem toggleWire_pt {X : Type} {enc : X ↪ List Bool}
    {word : X → List Bool} {target : X → ℕ} {active : X → Bool}
    (hw : ComputableInPolyTime word enc encBits) (ht : ComputableInPolyTime target enc encNat)
    (ha : ComputableInPolyTime active enc encBool) :
    ComputableInPolyTime (fun x => toggleWire (word x) (target x) (active x)) enc encBits := by
  have hl := (bits_encList_polyTime encBool).1.comp hw
  have hy := getWire_pt hw ht
  have hx := (of_finite (encIn := encProd encBool encBool) (encOut := encBool)
    (fun y : Bool × Bool => y.1 ^^ y.2)).comp (hy.prod ha)
  exact (bits_encList_polyTime encBool).2.comp (listSet_binary_with hl ht hx)

private abbrev GateArgs := ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))

private abbrev encGateArgs : GateArgs ↪ List Bool :=
  encSum encNat (encSum (encProd encNat encNat) (encProd encNat (encProd encNat encNat)))

private def gateArgs : ReversibleGate → GateArgs
  | .flip t => .inl t
  | .cnot a t => .inr (.inl (a, t))
  | .toffoli a b t => .inr (.inr (a, b, t))

private theorem runGateWord_pt :
    ComputableInPolyTime (fun x : List Bool × ReversibleGate => runGateWord x.1 x.2)
      (encProd encBits ReversibleGate.enc) encBits := by
  have hargs : ComputableInPolyTime gateArgs ReversibleGate.enc encGateArgs := .of_eq (fun x => rfl)
  have hflip : ComputableInPolyTime (fun x : List Bool × ℕ => toggleWire x.1 x.2 true)
      (encProd encBits encNat) encBits :=
    toggleWire_pt (fst _ _) (snd _ _) (const true)
  let ec := encProd encNat encNat
  let et := encProd encNat (encProd encNat encNat)
  have hcnot : ComputableInPolyTime (fun x : List Bool × (ℕ × ℕ) =>
      toggleWire x.1 x.2.2 (x.1[x.2.1]?.getD false)) (encProd encBits ec) encBits :=
    toggleWire_pt (fst _ _) (snd _ _).snd' (getWire_pt (fst _ _) (snd _ _).fst')
  have htoffoli : ComputableInPolyTime (fun x : List Bool × (ℕ × ℕ × ℕ) =>
      toggleWire x.1 x.2.2.2 (x.1[x.2.1]?.getD false && x.1[x.2.2.1]?.getD false))
      (encProd encBits et) encBits := by
    have hw := fst encBits et
    have h₁ := getWire_pt hw (snd _ _).fst'
    have h₂ := getWire_pt hw (snd _ _).snd'.fst'
    exact toggleWire_pt hw (snd _ _).snd'.snd'
      ((of_finite (encIn := encProd encBool encBool) (encOut := encBool)
        (fun y : Bool × Bool => y.1 && y.2)).comp (h₁.prod h₂))
  have hright : ComputableInPolyTime (fun x : List Bool × ((ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ)) =>
      x.2.elim (fun y => toggleWire x.1 y.2 (x.1[y.1]?.getD false))
        (fun y => toggleWire x.1 y.2.2 (x.1[y.1]?.getD false && x.1[y.2.1]?.getD false)))
      (encProd encBits (encSum ec et)) encBits :=
    sumElimSnd (left := fun w (y : ℕ × ℕ) => toggleWire w y.2 (w[y.1]?.getD false))
      (right := fun w (y : ℕ × ℕ × ℕ) =>
        toggleWire w y.2.2 (w[y.1]?.getD false && w[y.2.1]?.getD false)) hcnot htoffoli
  have h := (sumElimSnd (left := fun w t => toggleWire w t true)
    (right := fun w s =>
      s.elim (fun y : ℕ × ℕ => toggleWire w y.2 (w[y.1]?.getD false))
        (fun y : ℕ × ℕ × ℕ => toggleWire w y.2.2 (w[y.1]?.getD false && w[y.2.1]?.getD false)))
    hflip hright).comp
    ((fst encBits ReversibleGate.enc).prod (hargs.comp (snd _ _)))
  exact h.of_enc_eq fun ⟨word, gate⟩ => by cases gate <;> rfl

private theorem runGateWord_length (w : List Bool) (g : ReversibleGate) :
    (runGateWord w g).length = w.length := by
  cases g <;> simp [runGateWord, toggleWire]

private theorem read_ofFn {n : ℕ} (w : QWord n) (i : ℕ) :
    (List.ofFn w)[i]?.getD false = if h : i < n then w ⟨i, h⟩ else false := by
  by_cases hi : i < n <;> simp [hi]

private theorem toggleWire_ofFn {n : ℕ} (w : QWord n) (t : ℕ) (v : Bool) :
    toggleWire (List.ofFn w) t v = List.ofFn (fun i => if i.val = t then w i ^^ v else w i) := by
  apply List.ext_getElem
  · simp [toggleWire]
  · intro i hi hj
    by_cases ht : i = t
    · subst t
      simp [toggleWire, show i < n by simpa using hj]
    · simp [toggleWire, ht, Ne.symm ht]

private theorem runGateWord_ofFn {n : ℕ} (w : QWord n) (g : ReversibleGate) :
    runGateWord (List.ofFn w) g = List.ofFn (g.apply w) := by
  cases g <;> simp only [runGateWord, ReversibleGate.apply, toggleWire_ofFn, read_ofFn]

private theorem runGateWords_ofFn {n : ℕ} (w : QWord n) (gates : List ReversibleGate) :
    gates.foldl runGateWord (List.ofFn w) =
      List.ofFn (gates.foldl (fun state gate => gate.apply state) w) := by
  induction gates generalizing w with
  | nil => rfl
  | cons g gates ih =>
    rw [List.foldl_cons, List.foldl_cons, runGateWord_ofFn, ih]

private theorem ofFn_splitWord {n m : ℕ} (w : QWord (n + m)) :
    List.ofFn w = List.ofFn (splitWord n m w).1 ++ List.ofFn (splitWord n m w).2 := by
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    rfl
  · rw [Fin.append_right]
    rfl

private theorem ofFn_coherentBasis {b p : ℕ} (w : QWord (b + p + p)) :
    List.ofFn w = List.ofFn (coherentBasisEquiv b p w).1 ++
      List.ofFn (coherentBasisEquiv b p w).2.1 ++
      List.ofFn (coherentBasisEquiv b p w).2.2 := by
  exact (ofFn_splitWord w).trans
    (congrArg (· ++ List.ofFn (splitWord (b + p) p w).2) (ofFn_splitWord (splitWord (b + p) p w).1))

abbrev ClosedTapeActionInput := ℕ × ℕ × ReversibleCircuit × ℕ × List Bool

abbrev encClosedTapeActionInput : ClosedTapeActionInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd ReversibleCircuit.enc (encProd encNat encBits)))

private theorem reversibleCircuit_fields :
    ComputableInPolyTime (fun c : ReversibleCircuit => (c.workBits, c.gates))
      ReversibleCircuit.enc (encProd encUnary (encList ReversibleGate.enc)) := by
  exact .of_eq fun _ => rfl

private theorem readPadWord (n : ℕ) (word : List Bool) :
    List.ofFn (fun i : Fin n => word[i.val]?.getD false) = GCycle.zeroPadTake n word := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, GCycle.zeroPadTake, List.length_take, List.length_append,
      List.length_replicate]
    omega
  · intro i hi hj
    simp only [List.getElem_ofFn, GCycle.zeroPadTake, List.getElem_take]
    by_cases h : i < word.length
    · simp [List.getElem?_eq_getElem h, List.getElem_append_left h]
    · simp [List.getElem?_eq_none (Nat.le_of_not_gt h), List.getElem_append_right (Nat.le_of_not_gt h)]

private def initialGateWord (b p work : ℕ) (actor point : List Bool) : List Bool :=
  GCycle.zeroPadTake b actor ++ GCycle.zeroPadTake p point ++ List.replicate p false ++
    List.replicate work false

private theorem initialGateWord_pt {X : Type} {enc : X ↪ List Bool}
    {b p work : X → ℕ} {actor point : X → List Bool}
    (hb : ComputableInPolyTime b enc encUnary) (hp : ComputableInPolyTime p enc encUnary)
    (hw : ComputableInPolyTime work enc encUnary)
    (ha : ComputableInPolyTime actor enc encBits) (hx : ComputableInPolyTime point enc encBits) :
    ComputableInPolyTime (fun x => initialGateWord (b x) (p x) (work x) (actor x) (point x)) enc encBits := by
  have haz := bitsTakeWithInput (ha.bitsAppend ((bitsReplicate false).comp hb)) hb
  have hxz := bitsTakeWithInput (hx.bitsAppend ((bitsReplicate false).comp hp)) hp
  exact (haz.bitsAppend hxz |>.bitsAppend ((bitsReplicate false).comp hp)).bitsAppend
    ((bitsReplicate false).comp hw)

private theorem initialGateWord_eq (c : ReversibleCircuit) (b p : ℕ) (a x : List Bool) :
    List.ofFn (c.initial (fun i : Fin b => a[i.val]?.getD false)
      (fun i : Fin p => x[i.val]?.getD false) (fun _ => false)) =
      initialGateWord b p c.workBits a x := by
  let actor : QWord b := fun i => a[i.val]?.getD false
  let point : QWord p := fun i => x[i.val]?.getD false
  let target : QWord p := fun _ => false
  let work : QWord c.workBits := fun _ => false
  let data := (coherentBasisEquiv b p).symm (actor, point, target)
  let init := (splitWord (b + p + p) c.workBits).symm (data, work)
  have hout := ofFn_splitWord init
  have hdata := ofFn_coherentBasis data
  have hsplit : splitWord (b + p + p) c.workBits init = (data, work) := Equiv.apply_symm_apply _ _
  have hparts : coherentBasisEquiv b p data = (actor, point, target) := Equiv.apply_symm_apply _ _
  rw [hsplit] at hout
  rw [hparts] at hdata
  change List.ofFn init = _
  rw [hout, hdata]
  simp [actor, point, target, work, readPadWord, initialGateWord, List.ofFn_const]

private theorem targetGateWord_eq (c : ReversibleCircuit) (b p : ℕ) (a x : List Bool) :
    c.readTarget b p a x =
      ((c.gates.foldl runGateWord (initialGateWord b p c.workBits a x)).drop (b + p)).take p := by
  let init := c.initial (fun i : Fin b => a[i.val]?.getD false)
    (fun i : Fin p => x[i.val]?.getD false) (fun _ => false)
  rw [← initialGateWord_eq c, runGateWords_ofFn]
  change List.ofFn (coherentBasisEquiv b p (splitWord (b + p + p) c.workBits (c.run init)).1).2.2 =
    ((List.ofFn (c.run init)).drop (b + p)).take p
  let registers := splitWord (b + p + p) c.workBits (c.run init)
  let data := coherentBasisEquiv b p registers.1
  have h := (ofFn_splitWord (c.run init)).trans
    (congrArg (· ++ List.ofFn registers.2) (ofFn_coherentBasis registers.1))
  change List.ofFn data.2.2 = _
  rw [h]
  have hleft : (List.ofFn data.1 ++ List.ofFn data.2.1).length = b + p := by simp
  let front := List.ofFn data.1 ++ List.ofFn data.2.1
  let back := List.ofFn data.2.2 ++ List.ofFn registers.2
  rw [List.append_assoc (List.ofFn data.1 ++ List.ofFn data.2.1)]
  have hdrop : (front ++ back).drop (b + p) = back :=
    (congrArg (fun n => (front ++ back).drop n) hleft.symm).trans List.drop_left
  rw [show ((front ++ back).drop (b + p)) = back from hdrop]
  simpa only [back, List.length_ofFn] using
    (List.take_left (l₁ := List.ofFn data.2.2) (l₂ := List.ofFn registers.2)).symm

/-- The classical tape action admits a total polynomial-time implementation on the encoded
circuit, including when gate indices are out of range or the input point needs padding. -/
theorem closedTapeAction_polyTime :
    ComputableInPolyTime
      (fun x : ClosedTapeActionInput => closedTapeAction x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      encClosedTapeActionInput encBits := by
  let enc := encClosedTapeActionInput
  have ha : ComputableInPolyTime (id : ClosedTapeActionInput → ClosedTapeActionInput) enc enc := id'
  have hb := ha.fst'
  have hp := ha.snd'.fst'
  have hc := reversibleCircuit_fields.comp ha.snd'.snd'.fst'
  have hn := ha.snd'.snd'.snd'.fst'
  have hx := ha.snd'.snd'.snd'.snd'
  have hinit := initialGateWord_pt hb hp hc.fst' (Lib.Efficiency.polyTime_writeBits hb hn) hx
  have hrun := foldl_of_bounded_growth hc.snd' hinit runGateWord_pt (growth := 0) (by
    intro word gate
    simpa only [encBits_apply, runGateWord_length, Nat.add_zero] using Nat.le_refl word.length)
  exact (bitsTakeWithInput (bitsDropWithInput hrun (unary_add' hb hp)) hp).of_enc_eq fun x =>
    congrArg encBits (targetGateWord_eq x.2.2.1 x.1 x.2.1 (writeBits x.1 x.2.2.2.1) x.2.2.2.2)

open Turing.MultiTapePTM.Internal.Oracle
open Lib.EfficiencyAlt

private theorem tidyPrepend {ι α β γ : Type} {ein : α ↪ List Bool} {emid : β ↪ List Bool}
    {eout : γ ↪ List Bool} {f : α → β} {g : β → ProbComp γ} {U : ι → Set α}
    {V : ι → Set β} {q : ι → β → ℕ}
    (hf : ComputableInPolyTime f ein emid) (hg : TidyTimedOn emid eout g V q)
    (hvalid : ∀ i a, a ∈ U i → f a ∈ V i) :
    ∃ P : Polynomial ℕ, TidyTimedOn ein eout (g ∘ f) U
      (fun i a => P.eval (ein a).length + q i (f a)) := by
  obtain ⟨P, hprep⟩ := TidyTimedOn.of_polyTime (U := U) hf
  have hcomp := hprep.bind (r := fun i a => q i (f a)) hg (fun i a ha b hb => by
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hb
    subst b
    exact ⟨hvalid i a ha, le_rfl⟩)
  have hcomp' : TidyTimedOn ein eout (g ∘ f) U
      (fun i a => 5 * P.eval (ein a).length + q i (f a) + 9) :=
    hcomp.congr fun a => by simp
  obtain ⟨T, hm, ht⟩ := hcomp'
  refine ⟨5 * P + 9, T, hm, fun i a ha => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
  have hh : T a ≤ 5 * P.eval (ein a).length + q i (f a) + 9 := ht i a ha
  omega

private theorem tidyReadout {ι α β γ : Type} {ein : α ↪ List Bool} {emid : β ↪ List Bool}
    {eout : γ ↪ List Bool} {f : α → ProbComp β} {g : β → γ} {U : ι → Set α}
    {p : ι → α → ℕ}
    (hf : TidyTimedOn ein emid f U p) (hg : ComputableInPolyTime g emid eout) :
    ∃ Q : Polynomial ℕ, TidyTimedOn ein eout (fun a => g <$> f a) U
      (fun i a => Q.eval (p i a)) := by
  obtain ⟨P, hread⟩ := TidyTimedOn.of_polyTime (U := fun _ : ι => Set.univ) hg
  have hcomp := hf.bind (r := fun i a => P.eval (p i a)) hread (fun i a ha b hb => by
    exact ⟨Set.mem_univ _, Polynomial.eval_mono _ (hf.length_le i a ha b hb)⟩)
  have hcomp' : TidyTimedOn ein eout (fun a => g <$> f a) U
      (fun i a => 5 * p i a + P.eval (p i a) + 9) :=
    hcomp.congr fun a => by rw [bind_pure_comp]
  obtain ⟨T, hm, ht⟩ := hcomp'
  refine ⟨5 * Polynomial.X + P + 9, T, hm, fun i a ha => ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
    using ht i a ha

private noncomputable def onSome {α β : Type} (f : α → ProbComp β) (default : β)
    (input : Option α) : ProbComp β := input.elim (pure default) f

private theorem tidyOnSome {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → ProbComp β} {U : ι → Set α} {p : ι → α → ℕ} (fallback : α) (default : β)
    (hf : TidyTimedOn ein eout f U p) :
    ∃ P : Polynomial ℕ,
      TidyTimedOn (encSilentOption ein) eout (onSome f default)
        (fun i => {o | ∀ a, o = some a → a ∈ U i})
        (fun i o => P.eval (encSilentOption ein o).length + o.elim 0 (p i)) := by
  let enc := encSilentOption ein
  let V (i : ι) := {o : Option α | ∃ a ∈ U i, o = some a}
  have hget : ComputableInPolyTime (fun o : Option α => o.getD fallback) enc ein :=
    optionGetDWithInput id' (const fallback)
  have hvalid : ∀ i o, o ∈ V i → o.getD fallback ∈ U i := by
    rintro i o ⟨a, ha, rfl⟩
    exact ha
  obtain ⟨P, ty, hy, hty⟩ := tidyPrepend hget hf hvalid
  obtain ⟨Q, tn, hn, htn⟩ :=
    TidyTimedOn.of_polyTime (U := fun _ : ι => Set.univ)
      (ComputableInPolyTime.const (α := Option α) (encIn := enc) (encOut := eout) default)
  have htest : ComputableInPolyTime Option.isSome enc encBool := optionIsSome id'
  obtain ⟨c, d, ht⟩ := tidy_cond_polytime htest hy hn
  refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ d + P + Q + 10,
    fun a => c * ((enc a).length + 1) ^ d + (if a.isSome then ty a else tn a) + 10, ?_, ?_⟩
  · convert ht using 1
    funext o
    cases o <;> rfl
  · intro i o ho
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
    cases o with
    | none =>
      have hnn : tn none ≤ Q.eval (enc none).length := htn i none (Set.mem_univ _)
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Option.elim, Nat.add_zero]
      dsimp only [enc] at hnn ⊢
      omega
    | some a =>
      have hyy : ty (some a) ≤ P.eval (enc (some a)).length + p i a :=
        hty i (some a) ⟨a, ho a rfl, rfl⟩
      simp only [Option.isSome_some, ite_true, Option.elim]
      dsimp only [enc] at hyy ⊢
      omega

private abbrev ClosedEncInput := ℕ × List Bool × Bool

private abbrev encClosedEncInput : ClosedEncInput ↪ List Bool :=
  encProd encUnary (encProd encBits encBool)

private abbrev EncFrame := ℕ × List Bool × List Bool × Bool

private abbrev encEncFrame : EncFrame ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBool))

private abbrev InspectFrame := EncFrame × Option DescriptionHeader

private abbrev encInspectFrame : InspectFrame ↪ List Bool :=
  encProd encEncFrame (encSilentOption DescriptionHeader.enc)

private theorem params_b_unary : ComputableInPolyTime (fun lam : ℕ => (G.params lam).b)
    encUnary encUnary := by
  exact Lib.Efficiency.unary_of_polyBounded (Lib.GSetupAlt.params_b_binary.comp unary_to_binary) id'
    (PolyBounded.of_polynomiallyBounded _ Lib.GSetup.params_b_polynomiallyBounded)

private def prepareFrame (x : ClosedEncInput) : Option EncFrame :=
  (P2.readFrame x.2.1).map (fun fields => ((G.params x.1).b, fields.1, fields.2, x.2.2))

private theorem prepareFrame_pt :
    ComputableInPolyTime prepareFrame encClosedEncInput (encSilentOption encEncFrame) := by
  let enc := encClosedEncInput
  have h := Lib.GClosed.readFrame_polyTime.comp (snd encUnary (encProd encBits encBool)).fst'
  have hbase := fst enc (encProd encBits encBits)
  have htail := snd enc (encProd encBits encBits)
  have hsome : ComputableInPolyTime
      (fun y : ClosedEncInput × (List Bool × List Bool) =>
        some ((G.params y.1.1).b, y.2.1, y.2.2, y.1.2.2))
      (encProd enc (encProd encBits encBits)) (encSilentOption encEncFrame) :=
    (optionSome _).comp ((params_b_unary.comp hbase.fst').prod
      (htail.fst'.prod (htail.snd'.prod hbase.snd'.snd')))
  refine (h.optionElimWithInput
    (body := fun x fields => some ((G.params x.1).b, fields.1, fields.2, x.2.2))
    (const none) hsome).of_enc_eq fun x => ?_
  simp only [prepareFrame, Function.comp_apply]
  cases P2.readFrame x.2.1 <;> rfl

private abbrev EncConfig := ℕ × (List Bool × List Bool) × ℕ × (List Bool × List Bool) × Bool

private abbrev encEncConfig : EncConfig ↪ List Bool :=
  encProd encUnary (encProd encCohInput (encProd encNat (encProd (encProd encBits encBits) encBool)))

private def configFromHeader (x : EncFrame × DescriptionHeader) : Option EncConfig :=
  let (b, pp, fields, bit) := x.1
  let d := x.2
  if 2 ^ (b - 1) ≤ d.order ∧ d.order < 2 ^ b ∧ d.baseWord.length = d.pointBits ∧
      fields.length = d.tapeBits + 2 * d.pointBits then
    let body := fields.drop d.tapeBits
    some (b, (pp, fields.take d.tapeBits), d.order, (body.take d.pointBits, body.drop d.pointBits), bit)
  else none

private theorem configFromHeader_pt :
    ComputableInPolyTime configFromHeader
      (encProd encEncFrame DescriptionHeader.enc) (encSilentOption encEncConfig) := by
  let enc := encProd encEncFrame DescriptionHeader.enc
  let descFields := encProd encNat (encProd encNat (encProd encBits encNat))
  have hd : ComputableInPolyTime
      (fun d : DescriptionHeader => (d.order, d.pointBits, d.baseWord, d.tapeBits))
      DescriptionHeader.enc descFields := .of_eq fun _ => rfl
  have hdesc := hd.comp (snd encEncFrame DescriptionHeader.enc)
  have hb := (fst encEncFrame DescriptionHeader.enc).fst'
  have hpp := (fst encEncFrame DescriptionHeader.enc).snd'.fst'
  have hfields := (fst encEncFrame DescriptionHeader.enc).snd'.snd'.fst'
  have hbit := (fst encEncFrame DescriptionHeader.enc).snd'.snd'.snd'
  have ho := hdesc.fst'
  have hw := hdesc.snd'.fst'
  have ht := hdesc.snd'.snd'.snd'
  have hbase := length_bits.comp hdesc.snd'.snd'.fst'
  have hlen := length_bits.comp hfields
  have hmin := binary_two_pow.comp (unary_sub' hb (const 1))
  have hmax := binary_two_pow.comp hb
  have hlow := binary_le.comp (hmin.prod ho)
  have hhigh := binary_lt' ho hmax
  have hbaseLen := decide_eq' (unary_to_binary.comp hbase) hw
  have hfieldLen := decide_eq' (unary_to_binary.comp hlen)
    (binary_add' ht (binary_add' hw hw))
  let test (x : EncFrame × DescriptionHeader) :=
    decide (2 ^ (x.1.1 - 1) ≤ x.2.order ∧ x.2.order < 2 ^ x.1.1 ∧
      x.2.baseWord.length = x.2.pointBits ∧ x.1.2.2.1.length = x.2.tapeBits + 2 * x.2.pointBits)
  have htest : ComputableInPolyTime test enc encBool := by
    have hcombine : ComputableInPolyTime (fun x : Bool × Bool × Bool × Bool =>
        x.1 && x.2.1 && x.2.2.1 && x.2.2.2)
        (encProd encBool (encProd encBool (encProd encBool encBool))) encBool := of_finite _
    exact (hcombine.comp (hlow.prod (hhigh.prod (hbaseLen.prod hfieldLen)))).of_enc_eq fun x => by
      simp [test, Function.comp_apply, two_mul, Bool.and_assoc]
  have htc := binary_min_unary' hlen ht
  have hwc := binary_min_unary' hlen hw
  have htape := bitsTakeWithInput hfields htc
  have hbody := bitsDropWithInput hfields htc
  have hx := bitsTakeWithInput hbody hwc
  have hy := bitsDropWithInput hbody hwc
  have hcfg := (optionSome encEncConfig).comp
    (hb.prod ((hpp.prod htape).prod (ho.prod ((hx.prod hy).prod hbit))))
  refine (htest.ite' hcfg (const none)).of_enc_eq fun x => ?_
  rcases x with ⟨⟨b, pp, fields, bit⟩, d⟩
  simp only [configFromHeader, test, Function.comp_apply, decide_eq_true_eq]
  split
  · rename_i h
    rw [Nat.min_eq_right (by omega : d.tapeBits ≤ fields.length),
      Nat.min_eq_right (by omega : d.pointBits ≤ fields.length)]
  · rfl

private def prepareConfig (x : InspectFrame) : Option EncConfig :=
  x.2.elim none (fun desc => configFromHeader (x.1, desc))

private theorem prepareConfig_pt :
    ComputableInPolyTime prepareConfig encInspectFrame (encSilentOption encEncConfig) := by
  let enc := encInspectFrame
  have hsome : ComputableInPolyTime (fun x : InspectFrame × DescriptionHeader =>
      configFromHeader (x.1.1, x.2)) (encProd enc DescriptionHeader.enc)
      (encSilentOption encEncConfig) :=
    configFromHeader_pt.comp ((fst enc DescriptionHeader.enc).fst'.prod (snd _ _))
  exact (snd encEncFrame (encSilentOption DescriptionHeader.enc)).optionElimWithInput
    (body := fun x d => configFromHeader (x.1, d)) (const none) hsome

private def frameSupport (F : ActionFamily) (lam : ℕ) : Set EncFrame :=
  {f | f.1 = (G.params lam).b ∧ F.ValidWord f.1 f.2.1}

private def configSupport (F : ActionFamily) (lam : ℕ) : Set EncConfig :=
  {x | x.1 = (G.params lam).b ∧ F.ValidWord x.1 x.2.1.1 ∧ x.2.1.2.length = F.tapeBits x.1}

private def encSupport (F : ActionFamily) (lam : ℕ) : Set ClosedEncInput :=
  {x | x.1 = lam ∧ ∃ keys ∈ ((closedScheme F).keyLaw lam ()).support, keys.publicKey = x.2.1}

private def inspectFrame (F : ActionFamily) (x : EncFrame) : ProbComp (Option EncConfig) :=
  pure (prepareConfig (x, F.inspect x.2.1))

private theorem tidyMajorize {ι α β : Type} {ein : α ↪ List Bool} {eout : β ↪ List Bool}
    {f : α → ProbComp β} {U : ι → Set α} {p q : ι → α → ℕ}
    (h : TidyTimedOn ein eout f U p) (hle : ∀ i a, a ∈ U i → p i a ≤ q i a) :
    TidyTimedOn ein eout f U q := by
  obtain ⟨T, hT, hle'⟩ := h
  exact ⟨T, hT, fun i a ha => (hle' i a ha).trans (hle i a ha)⟩

private theorem inspectFrame_tidy (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TidyTimedOn encEncFrame (encSilentOption encEncConfig) (inspectFrame F)
      (frameSupport F) (fun i x => P.eval ((encEncFrame x).length + i)) := by
  obtain ⟨P, T, S, hm, ht⟩ := F.inspectTime
  obtain ⟨Q, hQ⟩ := Lib.GSetup.params_b_polynomiallyBounded.exists_polynomial_le
  let U (i : ℕ) : Set (List Bool) := {pp | F.ValidWord (G.params i).b pp}
  have hraw : DetTimedOn encBits (encSilentOption DescriptionHeader.enc) F.inspect U
      (fun i _ => (P.comp Q).eval i) := by
    refine ⟨T, S, hm, fun i pp hpp => (ht (G.params i).b pp hpp).trans ?_⟩
    change P.eval (G.params i).b ≤ (P.comp Q).eval i
    rw [Polynomial.eval_comp]
    exact Polynomial.eval_mono P (hQ i).2
  obtain ⟨c, hd⟩ := TidyTimedOn.of_det hraw
  have hv (lam : ℕ) (x : EncFrame) (hx : x ∈ frameSupport F lam) : x.2.1 ∈ U lam := by
    change F.ValidWord (G.params lam).b x.2.1
    exact hx.1 ▸ hx.2
  obtain ⟨P₁, h₁⟩ := tidyPrepend
    ((snd encUnary (encProd encBits (encProd encBits encBool))).fst') hd hv
  obtain ⟨P₂, h₂⟩ := h₁.pair (f := id) id'
  obtain ⟨P₃, h₃⟩ := tidyReadout h₂ prepareConfig_pt
  let P₄ := P₂ + P₁ + Polynomial.C c * (P.comp Q + 1)
  refine ⟨P₃.comp P₄, tidyMajorize (h₃.congr fun x => by simp [inspectFrame]) ?_⟩
  intro lam x hx
  change P₃.eval (P₂.eval (encEncFrame x).length +
      (P₁.eval (encEncFrame x).length + c * ((P.comp Q).eval lam + 1))) ≤
    (P₃.comp P₄).eval ((encEncFrame x).length + lam)
  conv_rhs => rw [Polynomial.eval_comp]
  apply Polynomial.eval_mono
  simp only [P₄, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
  have hL : (encEncFrame x).length ≤ (encEncFrame x).length + lam := Nat.le_add_right _ _
  have hR : lam ≤ (encEncFrame x).length + lam := Nat.le_add_left _ _
  have h₂ := Polynomial.eval_mono P₂ hL
  have h₁ := Polynomial.eval_mono P₁ hL
  have hmul := Nat.mul_le_mul_left c (Nat.add_le_add_right (Polynomial.eval_mono (P.comp Q) hR) 1)
  omega


private abbrev WithCoh := EncConfig × ReversibleCircuit

private abbrev encWithCoh : WithCoh ↪ List Bool := encProd encEncConfig ReversibleCircuit.enc

private def encodeEncPair (x : WithCoh × ℕ) : List Bool :=
  let (b, _, order, (left, right), bit) := x.1.1
  let circuit := x.1.2
  let width := left.length
  let a := x.2
  P2.closedFreshWord
    (closedTapeAction b width circuit a left,
      closedTapeAction b width circuit ((a + P2.bitNat bit) % order) right)

private theorem encodeEncPair_pt :
    ComputableInPolyTime encodeEncPair (encProd encWithCoh encNat) encBits := by
  have hcfg := (fst encWithCoh encNat).fst'
  have hb := hcfg.fst'
  have ho := hcfg.snd'.snd'.fst'
  have hx := hcfg.snd'.snd'.snd'.fst'.fst'
  have hy := hcfg.snd'.snd'.snd'.fst'.snd'
  have hbit := hcfg.snd'.snd'.snd'.snd'
  have hw := length_bits.comp hx
  have hc := (fst encWithCoh encNat).snd'
  have ha := snd encWithCoh encNat
  have hnum : ComputableInPolyTime P2.bitNat encBool encNat := of_finite _
  have hshift := binary_mod' (binary_add' ha (hnum.comp hbit)) ho
  have hl := closedTapeAction_polyTime.comp (hb.prod (hw.prod (hc.prod (ha.prod hx))))
  have hr := closedTapeAction_polyTime.comp (hb.prod (hw.prod (hc.prod (hshift.prod hy))))
  exact ((ComputableInPolyTime.const [false]).bitsAppend hl).bitsAppend hr |>.of_enc_eq
    (fun x => by rcases x with ⟨⟨⟨b, pp, order, ⟨l, r⟩, bit⟩, c⟩, a⟩; rfl)

private noncomputable def sampleAndEncode (x : WithCoh) : ProbComp (List Bool) := do
  let a ← drawActor x.1.1 x.1.2.2.1
  pure (encodeEncPair (x, a))

private theorem sampleAndEncode_pt :
    IsPPTOn encWithCoh encBits sampleAndEncode := by
  have hp := (fst encEncConfig ReversibleCircuit.enc).fst'.prod
    (fst encEncConfig ReversibleCircuit.enc).snd'.snd'.fst'
  exact (Lib.GSetup.drawActor_isPPTOn.preprocess hp).map_pair encodeEncPair_pt

private noncomputable def runConfig (F : ActionFamily) (x : EncConfig) : ProbComp (List Bool) :=
  sampleAndEncode (x, F.coh x.2.1)

private theorem runConfig_tidy (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TidyTimedOn encEncConfig encBits (runConfig F)
      (configSupport F) (fun i x => P.eval ((encEncConfig x).length + i)) := by
  obtain ⟨P, T, S, hm, ht⟩ := F.cohTime
  obtain ⟨Q, hQ⟩ := Lib.GSetup.params_b_polynomiallyBounded.exists_polynomial_le
  let U (i : ℕ) : Set (List Bool × List Bool) :=
    {x | F.ValidWord (G.params i).b x.1 ∧ x.2.length = F.tapeBits (G.params i).b}
  have hraw : DetTimedOn encCohInput ReversibleCircuit.enc F.coh U
      (fun i _ => (P.comp Q).eval i) := by
    refine ⟨T, S, hm, fun i pt hpt => (ht (G.params i).b pt hpt).trans ?_⟩
    change P.eval (G.params i).b ≤ (P.comp Q).eval i
    rw [Polynomial.eval_comp]
    exact Polynomial.eval_mono P (hQ i).2
  obtain ⟨c, hd⟩ := TidyTimedOn.of_det hraw
  have hv (lam : ℕ) (x : EncConfig) (hx : x ∈ configSupport F lam) : x.2.1 ∈ U lam := by
    change F.ValidWord (G.params lam).b x.2.1.1 ∧ x.2.1.2.length = F.tapeBits (G.params lam).b
    exact hx.1 ▸ hx.2
  obtain ⟨P₁, h₁⟩ := tidyPrepend
    ((snd encUnary (encProd encCohInput (encProd encNat (encProd (encProd encBits encBits) encBool)))).fst')
    hd hv
  obtain ⟨P₂, h₂⟩ := h₁.pair (f := id) id'
  have hlen : ∃ p : Polynomial ℕ, ∀ (i : ℕ) x, x ∈ (Set.univ : Set WithCoh) →
      (encWithCoh x).length ≤ p.eval (encWithCoh x).length :=
    ⟨Polynomial.X, fun _ _ _ => by simp⟩
  obtain ⟨P₃, h₃⟩ := TidyTimedOn.of_isPPTOn sampleAndEncode_pt hlen
  let C (i : ℕ) (x : EncConfig) :=
    P₂.eval (encEncConfig x).length + (P₁.eval (encEncConfig x).length + c * ((P.comp Q).eval i + 1))
  have hcomp := h₂.bind (r := fun i x => P₃.eval (C i x)) h₃ (fun i a ha b hb => by
    exact ⟨Set.mem_univ _, Polynomial.eval_mono _ (h₂.length_le i a ha b hb)⟩)
  let P₄ := P₂ + P₁ + Polynomial.C c * (P.comp Q + 1)
  refine ⟨5 * P₄ + P₃.comp P₄ + 9, tidyMajorize (hcomp.congr fun x => by simp [runConfig]) ?_⟩
  intro lam x hx
  have hC : C lam x ≤ P₄.eval ((encEncConfig x).length + lam) := by
    simp only [C, P₄, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_one]
    have hL : (encEncConfig x).length ≤ (encEncConfig x).length + lam := Nat.le_add_right _ _
    have hR : lam ≤ (encEncConfig x).length + lam := Nat.le_add_left _ _
    have h₂ := Polynomial.eval_mono P₂ hL
    have h₁ := Polynomial.eval_mono P₁ hL
    have hmul := Nat.mul_le_mul_left c (Nat.add_le_add_right (Polynomial.eval_mono (P.comp Q) hR) 1)
    omega
  change 5 * C lam x + P₃.eval (C lam x) + 9 ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_ofNat]
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left 5 hC) (Polynomial.eval_mono P₃ hC)) _


private theorem configFromHeader_valid {b : ℕ} (D : GroupAction b) (tape x y : List Bool)
    (hx : x.length = D.pointBits) (hy : y.length = D.pointBits) (bit : Bool) :
    configFromHeader ((b, D.pp, tape ++ (x ++ y), bit),
      ⟨D.order, D.pointBits, D.pointWord D.basePoint, tape.length⟩) =
      some (b, (D.pp, tape), D.order, (x, y), bit) := by
  have hwidth := Lib.GClosed.pointWord_length D D.basePoint
  have hlen : (tape ++ (x ++ y)).length = tape.length + 2 * D.pointBits := by
    simp only [List.length_append, hx, hy]
    omega
  simp only [configFromHeader, D.orderLower, D.orderUpper, hwidth, hlen, and_self, ite_true,
    List.take_left, List.drop_left, ← hx]

private theorem prepareFrame_valid (lam : ℕ) (pp tape x y : List Bool) (bit : Bool) :
    prepareFrame (lam, closedPublicKeyWord pp tape (x, y), bit) =
      some ((G.params lam).b, pp, tape ++ (x ++ y), bit) := by
  simp only [prepareFrame, closedPublicKeyWord, List.append_assoc,
    GCycle.readFrame_delimit_append, Option.map_some]

private theorem prepareConfig_valid {F : ActionFamily} {b : ℕ} {D : GroupAction b}
    (hD : F.ValidDescription D) (tape left right : List Bool) (ht : tape.length = F.tapeBits b)
    (hx : left.length = D.pointBits) (hy : right.length = D.pointBits) (bit : Bool) :
    prepareConfig ((b, D.pp, tape ++ (left ++ right), bit), F.inspect D.pp) =
      some (b, (D.pp, tape), D.order, (left, right), bit) := by
  rw [F.inspectSpec b D.pp D hD]
  change configFromHeader ((b, D.pp, tape ++ (left ++ right), bit),
    ⟨D.order, D.pointBits, D.pointWord D.basePoint, F.tapeBits b⟩) = _
  rw [← ht]
  exact configFromHeader_valid D tape left right hx hy bit

/-- At every supported stage, the successful intermediate fields are in the domain of Inspect
and Coh. A failed Setup takes the empty branch. -/
private theorem encSupport_prepare (F : ActionFamily) (lam : ℕ) (a : ClosedEncInput)
    (ha : a ∈ encSupport F lam) :
    ∀ frame, prepareFrame a = some frame → frame ∈ frameSupport F lam ∧
      ∀ cfg, prepareConfig (frame, F.inspect frame.2.1) = some cfg → cfg ∈ configSupport F lam := by
  obtain ⟨hlam, keys, hkeys, hpk⟩ := ha
  rcases a with ⟨i, pk, bit⟩
  change i = lam at hlam
  change keys.publicKey = pk at hpk
  subst i
  subst pk
  let p := G.params lam
  change keys ∈ (ProbComp.eval (closedKeyGen F p)).support at hkeys
  rcases Lib.GClosed.closedKeyGen_support F p hkeys with hfail | ⟨D, tape, origin, secret, actors, hD, ht, hkey⟩
  · rw [hfail]
    simp [prepareFrame, closedKeyWords, P2.readFrame]
  · let key := GCycle.closedKeyFromActors F p D tape origin secret actors
    let left := key.points.1
    let right := key.points.2
    change keys = closedKeyWords (some key) at hkey
    rw [hkey]
    have hprep := prepareFrame_valid lam D.pp tape left right bit
    change prepareFrame (lam, (closedKeyWords (some key)).publicKey, bit) = _ at hprep
    intro f hf
    rw [hprep] at hf
    cases hf
    have hpp : F.ValidWord p.b D.pp := (F.descriptionSupport p.b D.pp).mpr ⟨D, hD⟩
    refine ⟨⟨rfl, hpp⟩, fun cfg hcfg => ?_⟩
    have heq := @prepareConfig_valid F p.b D hD tape left right ht
      (GCycle.closedTapeAction_length ..) (GCycle.closedTapeAction_length ..) bit
    change prepareConfig ((p.b, D.pp, tape ++ (left ++ right), bit), F.inspect D.pp) = some cfg at hcfg
    have he := Option.some.inj (hcfg.symm.trans heq)
    rw [he]
    exact ⟨rfl, hpp, ht⟩

private theorem decodeClosedFields_of_length (w t : ℕ) (fields : List Bool)
    (hlen : fields.length = t + 2 * w) :
    (decodeClosedPublicFields w t fields).map
      (fun z => (z.1, List.ofFn z.2.1, List.ofFn z.2.2)) =
      some (fields.take t, (fields.drop t).take w, (fields.drop t).drop w) := by
  let body := fields.drop t
  let left := body.take w
  let right := body.drop w
  let a : QWord w := GCycle.samplerInputWord w left
  let b : QWord w := GCycle.samplerInputWord w right
  have hbody : body.length = 2 * w := by simp [body, hlen]
  have hleft : left.length = w := by simp only [left, List.length_take, hbody]; omega
  have hright : right.length = w := by simp only [right, List.length_drop, hbody]; omega
  have ha : List.ofFn a = left := GCycle.ofFn_samplerInputWord_of_length hleft
  have hb : List.ofFn b = right := GCycle.ofFn_samplerInputWord_of_length hright
  have hsplit : body = List.ofFn a ++ List.ofFn b := by
    rw [ha, hb]
    exact (List.take_append_drop w body).symm
  have hpair : P2.decodePointPair w body = some (a, b) := by
    rw [hsplit]
    exact Lib.GClosed.decode_rawPointPairWord (a, b)
  unfold decodeClosedPublicFields
  rw [ite_eq_right (show ¬ t > fields.length by omega)]
  change ((P2.decodePointPair w body).bind (fun r => some (fields.take t, r))).map _ = _
  rw [hpair]
  simp only [Option.bind_some, Option.map_some, ha, hb]
  rfl

private theorem decodeClosedFields_of_badLength (w t : ℕ) (fields : List Bool)
    (hlen : fields.length ≠ t + 2 * w) :
    decodeClosedPublicFields w t fields = none := by
  by_cases ht : t > fields.length
  · simp [decodeClosedPublicFields, ht]
  · have hbody : fields.length - t ≠ 2 * w := by omega
    simp [decodeClosedPublicFields, ht, P2.decodePointPair, hbody]

private noncomputable def runHeader (F : ActionFamily) (b : ℕ) (pp fields : List Bool)
    (bit : Bool) (d : DescriptionHeader) : ProbComp (List Bool) :=
  if 2 ^ (b - 1) ≤ d.order ∧ d.order < 2 ^ b ∧ d.baseWord.length = d.pointBits then
    match decodeClosedPublicFields d.pointBits d.tapeBits fields with
    | none => pure []
    | some (tape, (x, y)) => do
      let actor ← drawActor b d.order
      pure (P2.closedFreshWord (closedTapePair b d (F.coh (pp, tape)) (List.ofFn x, List.ofFn y) actor bit))
  else pure []

private theorem runHeader_agrees (F : ActionFamily) (b : ℕ) (pp fields : List Bool)
    (bit : Bool) (d : DescriptionHeader) :
    onSome (runConfig F) [] (configFromHeader ((b, pp, fields, bit), d)) =
      runHeader F b pp fields bit d := by
  by_cases hd : 2 ^ (b - 1) ≤ d.order ∧ d.order < 2 ^ b ∧ d.baseWord.length = d.pointBits
  · by_cases hlen : fields.length = d.tapeBits + 2 * d.pointBits
    · have h := decodeClosedFields_of_length d.pointBits d.tapeBits fields hlen
      rcases hdec : decodeClosedPublicFields d.pointBits d.tapeBits fields with _ | ⟨tape, x, y⟩
      · rw [hdec] at h
        cases h
      · rw [hdec, Option.map_some] at h
        have he := Option.some.inj h
        obtain ⟨ht, hxy⟩ := Prod.mk.inj he
        obtain ⟨hx, hy⟩ := Prod.mk.inj hxy
        simp only [configFromHeader, hd.1, hd.2.1, hd.2.2, hlen, and_self, ite_true, onSome,
          Option.elim, runHeader, hdec, runConfig, sampleAndEncode, encodeEncPair,
          closedTapePair, ← hx, ← hy, ← ht, List.length_ofFn]
    · have hdec := decodeClosedFields_of_badLength d.pointBits d.tapeBits fields hlen
      simp [configFromHeader, hlen, runHeader, hd, hdec, onSome]
  · have hfalse : ¬ (2 ^ (b - 1) ≤ d.order ∧ d.order < 2 ^ b ∧ d.baseWord.length = d.pointBits ∧
      fields.length = d.tapeBits + 2 * d.pointBits) := fun h => hd ⟨h.1, h.2.1, h.2.2.1⟩
    simp [configFromHeader, hfalse, runHeader, hd, onSome]

private noncomputable def encryptModel (F : ActionFamily) (a : ClosedEncInput) : ProbComp (List Bool) := do
  let config ← onSome (inspectFrame F) none (prepareFrame a)
  onSome (runConfig F) [] config

private theorem encryptModel_agrees (F : ActionFamily) (a : ClosedEncInput) :
    ProbComp.eval (encryptModel F a) = ProbComp.eval ((closedScheme F).encryptOn a) := by
  rcases a with ⟨lam, pk, bit⟩
  change ProbComp.eval (encryptModel F (lam, pk, bit)) =
    ProbComp.eval (closedEnc F (G.params lam) pk bit)
  unfold encryptModel prepareFrame closedEnc
  dsimp only
  generalize (G.params lam).b = b
  cases hread : P2.readFrame pk with
  | none =>
    simp [hread, onSome, readClosedKey]
  | some fields =>
    obtain ⟨pp, payload⟩ := fields
    cases hdesc : F.inspect pp with
    | none =>
      simp [hread, onSome, inspectFrame,
        prepareConfig, hdesc, readClosedKey, closedHeader]
    | some d =>
      have h := congrArg ProbComp.eval (runHeader_agrees F b pp payload bit d)
      simp only [Option.map_some, onSome, Option.elim,
        inspectFrame, prepareConfig, hdesc, pure_bind]
      change ProbComp.eval (onSome (runConfig F) [] (configFromHeader
          ((b, pp, payload, bit), d))) = _
      rw [h]
      by_cases hd : 2 ^ (b - 1) ≤ d.order ∧ d.order < 2 ^ b ∧ d.baseWord.length = d.pointBits
      · have hkey : readClosedKey F b pk = some (pp, d, payload) := by
          simp [readClosedKey, closedHeader, hread, hdesc, hd]
        simp only [hkey, runHeader, hd, and_self, ite_true]
        cases decodeClosedPublicFields d.pointBits d.tapeBits payload <;> rfl
      · have hkey : readClosedKey F b pk = none := by
          simp [readClosedKey, closedHeader, hread, hdesc, hd]
        simp only [hkey, runHeader, hd, ite_false]


private theorem encSupport_encoding_width (F : ActionFamily) :
    ∃ P : Polynomial ℕ, ∀ lam a, a ∈ encSupport F lam →
      (encClosedEncInput a).length ≤ P.eval lam := by
  obtain ⟨Q, hQ⟩ := Lib.GClosed.closedKeyLaw_widths F
  refine ⟨2 * Polynomial.X + 2 * Q + 3, ?_⟩
  intro lam a ha
  obtain ⟨hlam, keys, hkeys, hpk⟩ := ha
  have h := (le_max_left keys.publicKey.length _).trans (hQ lam keys hkeys)
  have hpk' : a.2.1.length ≤ Q.eval lam := hpk ▸ h
  have hlam' : a.1 = lam := hlam
  rcases a with ⟨i, pk, bit⟩
  cases bit <;> simp [encClosedEncInput, encUnary_apply] at hlam' hpk' ⊢ <;> omega

private theorem optional_clock_le {α : Type} {enc : α ↪ List Bool}
    (P Q B : Polynomial ℕ) (lam : ℕ) (o : Option α)
    (h : (encSilentOption enc o).length ≤ B.eval lam) :
    Q.eval (encSilentOption enc o).length +
      o.elim 0 (fun a => P.eval ((enc a).length + lam)) ≤
        (Q.comp B + P.comp (B + Polynomial.X)).eval lam := by
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_X]
  refine Nat.add_le_add (Polynomial.eval_mono Q h) ?_
  cases o with
  | none => exact Nat.zero_le _
  | some a =>
    have ha : (enc a).length ≤ (encSilentOption enc (some a)).length := by
      simp [encSilentOption_some]
    exact Polynomial.eval_mono P (Nat.add_le_add_right (ha.trans h) _)

private theorem preparedConfig_support (F : ActionFamily) (lam : ℕ) (a : ClosedEncInput)
    (ha : a ∈ encSupport F lam) {x : Option EncConfig}
    (hx : x ∈ (ProbComp.eval (onSome (inspectFrame F) none (prepareFrame a))).support) :
    ∀ cfg, x = some cfg → cfg ∈ configSupport F lam := by
  cases h : prepareFrame a with
  | none =>
    rw [h, onSome, Option.elim, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    cases hx
    intro cfg hcfg
    cases hcfg
  | some frame =>
    rw [h, onSome, Option.elim, inspectFrame, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hx
    intro cfg hcfg
    exact (encSupport_prepare F lam a ha frame h).2 cfg (hx.symm.trans hcfg)

private theorem encryptModel_tidy (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TidyTimedOn encClosedEncInput encBits (encryptModel F) (encSupport F)
      (fun i _ => P.eval i) := by
  obtain ⟨Q, hQ⟩ := encSupport_encoding_width F
  obtain ⟨P₀, h₀⟩ := TidyTimedOn.of_polyTime (U := encSupport F) prepareFrame_pt
  let M₀ := P₀.comp Q
  have hprep : TidyTimedOn encClosedEncInput (encSilentOption encEncFrame)
      (fun a => pure (prepareFrame a)) (encSupport F) (fun i _ => M₀.eval i) :=
    tidyMajorize h₀ fun i a ha => by
      change P₀.eval (encClosedEncInput a).length ≤ (P₀.comp Q).eval i
      rw [Polynomial.eval_comp]
      exact Polynomial.eval_mono P₀ (hQ i a ha)
  obtain ⟨P₁, h₁⟩ := inspectFrame_tidy F
  obtain ⟨R₁, hopt₁⟩ := tidyOnSome (0, [], [], false) none h₁
  let M₁ := R₁.comp M₀ + P₁.comp (M₀ + Polynomial.X)
  have hfirst := hprep.bind (r := fun i _ => M₁.eval i) hopt₁ (fun i a ha f hf => by
    refine ⟨?_, optional_clock_le P₁ R₁ M₀ i f (hprep.length_le i a ha f hf)⟩
    rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hf
    subst f
    intro frame hframe
    exact (encSupport_prepare F i a ha frame hframe).1)
  let C₁ := 5 * M₀ + M₁ + 9
  have hfirst' : TidyTimedOn encClosedEncInput (encSilentOption encEncConfig)
      (fun a => onSome (inspectFrame F) none (prepareFrame a)) (encSupport F)
      (fun i _ => C₁.eval i) := by
    simpa only [C₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, pure_bind]
      using hfirst
  obtain ⟨P₂, h₂⟩ := runConfig_tidy F
  obtain ⟨R₂, hopt₂⟩ := tidyOnSome (0, ([], []), 0, ([], []), false) [] h₂
  let M₂ := R₂.comp C₁ + P₂.comp (C₁ + Polynomial.X)
  have hfinal := hfirst'.bind (r := fun i _ => M₂.eval i) hopt₂ (fun i a ha x hx =>
    ⟨preparedConfig_support F i a ha hx,
      optional_clock_le P₂ R₂ C₁ i x (hfirst'.length_le i a ha x hx)⟩)
  refine ⟨5 * C₁ + M₂ + 9, ?_⟩
  simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    using hfinal.congr (g := encryptModel F) (fun a => rfl)

/-- Closed Enc is realized exactly on every typed input. On supported public keys, one
polynomial in the security parameter bounds the complete computation. -/
theorem closedEnc_timedOn (F : ActionFamily) :
    ∃ P : Polynomial ℕ, TimedOn (encProd encUnary (encProd encBits encBool)) encBits (closedScheme F).encryptOn
      (fun _ : Unit => {a | ∃ keys ∈ ((closedScheme F).keyLaw a.1 ()).support, keys.publicKey = a.2.1})
      (fun _ a => P.eval a.1) := by
  obtain ⟨P, h⟩ := encryptModel_tidy F
  obtain ⟨T, hT, ht⟩ := (h.congr (encryptModel_agrees F)).toTimedOn
  exact ⟨P, T, hT, fun _ a ha => ht a.1 a ⟨rfl, ha⟩⟩


end LevelledHE.Lib.GCycleAlt

end
