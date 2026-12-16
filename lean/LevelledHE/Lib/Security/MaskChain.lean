module

public import LevelledHE.Lib.Security.MaskDraw
public import LevelledHE.Lib.Security.MaskReplayWord
import LevelledHE.Lib.SecureAlt.PaillierStepDraw

/-! The chain sampler with one matrix and masked exponent omitted. -/

/-! Adapted from the first version’s `Lib/Secure/MaskChain.lean`. -/

@[expose] public section

open LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

namespace LevelledHE.Lib.Security

open Cslib SecureAlt

/-- The two cuts on either side of a selected mask. -/
noncomputable def MaskSlot.stepCut (s : MaskSlot) (P : SchemeParams) (kept : Bool) : ℕ :=
  s.index P + kept.toNat

private theorem decide_lt_stepCut_eq {P : SchemeParams} {s : MaskSlot} (kept : Bool)
    {j : ℕ} (hj : j ≠ s.index P) :
    decide (j < s.stepCut P kept) = decide (j < s.index P) := by
  cases kept
  · change decide (j < s.index P + 0) = decide (j < s.index P)
    rw [Nat.add_zero]
  · have h : j < s.stepCut P true ↔ j < s.index P := by
      simp only [MaskSlot.stepCut, Bool.toNat_true]
      omega
    by_cases h' : j < s.stepCut P true
    · rw [decide_eq_true h', decide_eq_true (h.mp h')]
    · rw [decide_eq_false h', decide_eq_false (fun he => h' (h.mpr he))]

private theorem maskIndex_pos (P : SchemeParams) (s : MaskSlot) : 0 < s.index P := by
  simp only [MaskSlot.index, maskSlot, transitionStart]
  omega

private theorem challenge_kept_at_step (P : SchemeParams) (s : MaskSlot) (kept : Bool) :
    decide (0 < s.stepCut P kept) = true := by
  apply decide_eq_true
  have h := maskIndex_pos P s
  unfold MaskSlot.stepCut
  omega

private theorem drawHybridKeyBits_stepCut_eq {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) {i : ℕ} (hi : i < L) (kept : Bool) (N : ℕ) (x : ℕ → Bool) :
    drawHybridKeyBits P i (s.stepCut P kept) N x = drawHybridKeyBits P i (s.index P) N x := by
  unfold drawHybridKeyBits
  apply listMapM_congr
  intro j hj
  have hne := paillierIndex_ne_maskIndex (L := L) (a := .keyBit i j)
    ⟨hi, List.mem_range.mp hj⟩ hs
  change keyBitSlot P i j ≠ s.index P at hne
  rw [decide_lt_stepCut_eq kept hne]

private theorem drawHybridMonomials_stepCut_eq {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) {i h : ℕ} (hi : i < L) (hh : h < P.Gamma) (kept : Bool)
    (N : ℕ) (f : List (List ℕ)) :
    drawHybridMonomials P i h (s.stepCut P kept) N f =
      drawHybridMonomials P i h (s.index P) N f := by
  unfold drawHybridMonomials
  apply listMapM_congr
  intro j hj
  have hj' : j.2 < (monomialSets P.toTransitionParams).length := by
    simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hj
  have hne := paillierIndex_ne_maskIndex (L := L) (a := .monomial i h j.2) ⟨hi, hh, hj'⟩ hs
  change monomialSlot P i h j.2 ≠ s.index P at hne
  rw [decide_lt_stepCut_eq kept hne]

private theorem compare_at_selected_mask {P : SchemeParams} (s : MaskSlot) (kept : Bool) :
    decide (maskSlot P s.layer s.transition s.primeIndex < s.stepCut P kept) = kept := by
  cases kept <;> simp [MaskSlot.stepCut, MaskSlot.index]

private theorem compare_at_other_mask {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) {i h j : ℕ} (hi : i < L) (hh : h < P.Gamma)
    (hj : j < (rList P.toTransitionParams).length) (hne : (⟨i, h, j⟩ : MaskSlot) ≠ s)
    (kept : Bool) :
    decide (maskSlot P i h j < s.stepCut P kept) =
      decide (maskSlot P i h j < s.index P) :=
  decide_lt_stepCut_eq kept (fun he => hne (maskIndex_inj ⟨hi, hh, hj⟩ hs he))

/-- When the cut is at a mask, all monomial ciphertexts in its transition are uniform
and the ciphertext draws are independent of the masks. -/
theorem drawHybridMonomials_selected_eq {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) (kept : Bool) (N : ℕ) (f : List (List ℕ)) :
    drawHybridMonomials P s.layer s.transition (s.stepCut P kept) N f =
      drawHybridMonomials P s.layer s.transition (s.index P) N [] := by
  rw [drawHybridMonomials_stepCut_eq hs hs.1 hs.2.1 kept]
  unfold drawHybridMonomials
  apply listMapM_congr
  intro j _
  have hs' := hs.2.2
  have hnot : ¬ monomialSlot P s.layer s.transition j.2 < s.index P := by
    simp only [monomialSlot, MaskSlot.index, maskSlot]
    omega
  simp only [hnot, decide_false, drawHybridEncrypt, Bool.false_eq_true, ↓reduceIte]

/-- One ordinary transition in a chain hybrid. -/
noncomputable def drawMaskHybridTransition (P : SchemeParams) (i h cut N N' : ℕ) :
    DrawComp TransitionData := do
  let m ← drawHybridMasked P i h cut fun j => (decExp N P.toTransitionParams.Q).testBit j
  let mons ← drawHybridMonomials P i h cut N' m.2.1
  pure ⟨N, N', m.1, m.2.2, mons⟩

private theorem drawMaskHybridTransition_other {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) {i h : ℕ} (hi : i < L) (hh : h < P.Gamma)
    (hne : i ≠ s.layer ∨ h ≠ s.transition) (kept : Bool) (N N' : ℕ) :
    drawMaskHybridTransition P i h (s.stepCut P kept) N N' =
      drawMaskHybridTransition P i h (s.index P) N N' := by
  unfold drawMaskHybridTransition
  have hm : drawHybridMasked P i h (s.stepCut P kept)
      (fun j => (decExp N P.toTransitionParams.Q).testBit j) =
    drawHybridMasked P i h (s.index P) (fun j => (decExp N P.toTransitionParams.Q).testBit j) := by
    unfold drawHybridMasked
    let pack : List (List (List ℕ) × List ℕ × List ℕ) →
        DrawComp (List (List (List ℕ)) × List (List ℕ) × List (List ℕ)) :=
      fun rows => pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))
    change (_ >>= pack) = (_ >>= pack)
    apply congrArg (fun p => Bind.bind p pack)
    apply listMapM_congr
    intro r hr
    have hj : r.2 < (rList P.toTransitionParams).length := by
      simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hr
    have hne' : (⟨i, h, r.2⟩ : MaskSlot) ≠ s := by
      intro he
      exact hne.elim (fun him => him (congrArg MaskSlot.layer he))
        (fun hhm => hhm (congrArg MaskSlot.transition he))
    rw [compare_at_other_mask hs hi hh hj hne' kept]
  rw [hm]
  apply congrArg (Bind.bind (drawHybridMasked P i h (s.index P)
    (fun j => (decExp N P.toTransitionParams.Q).testBit j)))
  funext m
  rw [drawHybridMonomials_stepCut_eq hs hi hh kept]

private theorem map_listMapM {α β γ : Type} {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List α) (f : α → m β) (g : β → γ) :
    List.map g <$> xs.mapM f = xs.mapM (fun x => g <$> f x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons, map_bind, map_pure, List.map_cons]
    rw [← ih]
    simp only [bind_map_left]

private theorem set_eq_modify_const {α : Type} (xs : List α) (j : ℕ) (a : α) :
    xs.modify j (fun _ => a) = xs.set j a := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons x xs ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change x :: xs.modify j (fun _ => a) = x :: xs.set j a
      rw [ih]

private theorem map_modify_of_comm {α β : Type} (xs : List α) (j : ℕ)
    (f : α → α) (g : α → β) (h : β → β) (he : ∀ x, g (f x) = h (g x)) :
    (xs.modify j f).map g = (xs.map g).modify j h := by
  induction xs generalizing j with
  | nil => cases j <;> rfl
  | cons x xs ih =>
    cases j with
    | zero => simp only [List.modify_zero_cons, List.map_cons, he]
    | succ j => simp only [List.modify_succ_cons, List.map_cons, ih j]

noncomputable def drawMaskPublicRow (P : SchemeParams) (s : MaskSlot)
    (x : ℕ → Bool) (cut j : ℕ) : DrawComp MaskOutput :=
  (fun m => (m.1, m.2.2)) <$> drawHybridMask P ((rList P.toTransitionParams).getD j 3) x
    (decide (maskSlot P s.layer s.transition j < cut))

noncomputable def drawMaskTransitionRows (P : SchemeParams) (s : MaskSlot)
    (N N' : ℕ) (row : ℕ → DrawComp MaskOutput) : DrawComp TransitionData := do
  let rows ← (List.range (rList P.toTransitionParams).length).mapM row
  let mons ← drawHybridMonomials P s.layer s.transition (s.index P) N' []
  pure ⟨N, N', rows.map Prod.fst, rows.map Prod.snd, mons⟩

private theorem drawMaskHybridTransition_selected {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) (kept : Bool) (N N' : ℕ) :
    drawMaskHybridTransition P s.layer s.transition (s.stepCut P kept) N N' =
      drawMaskTransitionRows P s N N'
        (drawMaskPublicRow P s (fun j => (decExp N P.toTransitionParams.Q).testBit j)
          (s.stepCut P kept)) := by
  unfold drawMaskHybridTransition drawHybridMasked drawMaskTransitionRows drawMaskPublicRow
  simp only [drawHybridMonomials_selected_eq hs kept, bind_assoc, pure_bind,
    zipIdx_eq_range_map_getD (rList P.toTransitionParams) 3, List.mapM_map, Function.comp_def]
  let f (j : ℕ) := drawHybridMask P ((rList P.toTransitionParams).getD j 3)
    (fun j => (decExp N P.toTransitionParams.Q).testBit j)
    (decide (maskSlot P s.layer s.transition j < s.stepCut P kept))
  rw [← map_listMapM _ f (fun m => (m.1, m.2.2))]
  simp only [bind_map_left, Function.comp_def, List.map_map]
  rfl

/-- The transition containing the selected position, leaving two blank entries there. -/
noncomputable def drawMaskAuxTransition (P : SchemeParams) (s : MaskSlot) (N N' : ℕ) :
    DrawComp TransitionData :=
  drawMaskTransitionRows P s N N' fun j => if j = s.primeIndex then pure ([], []) else
    drawMaskPublicRow P s (fun i => (decExp N P.toTransitionParams.Q).testBit i) (s.index P) j

private def patchMaskTransition (s : MaskSlot) (z : MaskOutput) (data : TransitionData) :
    TransitionData :=
  { data with A := data.A.set s.primeIndex z.1, y := data.y.set s.primeIndex z.2 }

noncomputable def maskChallengeLaw (P : SchemeParams) (s : MaskSlot)
    [NeZero (s.prime P)] (kept : Bool) (shift : List ℕ) : PMF MaskOutput :=
  maskOutputLaw (s.prime P) (4 * P.t) (P.d (s.prime P)) (P.tau (s.prime P)) (P.w (s.prime P)) kept shift

private theorem exactEval_drawMaskHybridTransition_selected (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L) [NeZero (s.prime (S.prm n))] (kept : Bool) (N N' : ℕ) :
    let P := S.prm n
    let x := fun j => (decExp N P.toTransitionParams.Q).testBit j
    DrawComp.exactEval (drawMaskHybridTransition P s.layer s.transition (s.stepCut P kept) N N') =
      (maskChallengeLaw P s kept (maskShift P.t x)).bind fun z =>
        (DrawComp.exactEval (drawMaskAuxTransition P s N N')).map (patchMaskTransition s z) := by
  dsimp only
  let P := S.prm n
  let x := fun j => (decExp N P.toTransitionParams.Q).testBit j
  let f := drawMaskPublicRow P s x (s.stepCut P kept)
  let g := fun j => if j = s.primeIndex then pure ([], []) else drawMaskPublicRow P s x (s.index P) j
  let μ := maskChallengeLaw P s kept (maskShift P.t x)
  have hselected : DrawComp.exactEval (f s.primeIndex) = μ.bind (fun z =>
      (DrawComp.exactEval (g s.primeIndex)).map (fun _ => z)) := by
    simp only [g, ↓reduceIte, exactEval_pure, PMF.pure_map]
    rw [PMF.bind_pure]
    unfold f drawMaskPublicRow
    rw [compare_at_selected_mask]
    exact exactEval_drawHybridMask_public hSamplers S n (s.prime P) hTests (s.prime_mem_rList hs) x kept
  have hrest : ∀ j < (rList P.toTransitionParams).length, j ≠ s.primeIndex → f j = g j := by
    intro j hj hne
    have hne' : (⟨s.layer, s.transition, j⟩ : MaskSlot) ≠ s :=
      fun h => hne (congrArg MaskSlot.primeIndex h)
    simp only [f, g, ite_eq_right hne, drawMaskPublicRow]
    rw [compare_at_other_mask (P := P) hs hs.1 hs.2.1 hj hne' kept]
  rw [drawMaskHybridTransition_selected hs kept]
  unfold drawMaskAuxTransition drawMaskTransitionRows
  simp only [exactEval_bind, exactEval_pure]
  rw [exactEval_range_mapM_factor_modify _ _ f g μ (fun z _ => z) hselected hrest,
    PMF.bind_bind]
  apply congrArg (PMF.bind μ)
  funext z
  rw [PMF.bind_map, PMF.map_bind]
  apply congrArg (PMF.bind (DrawComp.exactEval ((List.range (rList P.toTransitionParams).length).mapM g)))
  funext rows
  rw [PMF.map_bind]
  simp only [PMF.pure_map, Function.comp_apply, patchMaskTransition, set_eq_modify_const, List.map_set]

/-- Build a layer using the hybrid's key bits and the supplied transition draws. -/
noncomputable def drawMaskLayer (P : SchemeParams) (i cut M : ℕ) (Nm : ℕ → ℕ)
    (keys : ℕ → DrawComp TransitionData) : DrawComp (List ℕ × List TransitionData) := do
  let bits ← drawHybridKeyBits P i cut (Nm 0) fun j => (decExpOne M).testBit j
  let transitions ← (List.range P.Gamma).mapM keys
  pure (bits, transitions)

/-- Layer of the auxiliary sampler, omitting the chosen values when it reaches their transition. -/
noncomputable def drawMaskAuxLayer (P : SchemeParams) (s : MaskSlot) (M : ℕ → ℕ)
    (Nm : ℕ → ℕ → ℕ) (i : ℕ) : DrawComp (List ℕ × List TransitionData) :=
  drawMaskLayer P i (s.index P) (M i) (Nm i) fun h =>
    if i = s.layer ∧ h = s.transition then drawMaskAuxTransition P s (Nm i h) (Nm i (h + 1))
    else drawMaskHybridTransition P i h (s.index P) (Nm i h) (Nm i (h + 1))

private noncomputable def drawMaskHybridLayer (P : SchemeParams) (cut : ℕ) (M : ℕ → ℕ)
    (Nm : ℕ → ℕ → ℕ) (i : ℕ) : DrawComp (List ℕ × List TransitionData) :=
  drawMaskLayer P i cut (M i) (Nm i) fun h =>
    drawMaskHybridTransition P i h cut (Nm i h) (Nm i (h + 1))

private def patchMaskLayer (s : MaskSlot) (z : MaskOutput) (layer : List ℕ × List TransitionData) :
    List ℕ × List TransitionData :=
  (layer.1, layer.2.modify s.transition (patchMaskTransition s z))

private theorem drawMaskHybridLayer_other {P : SchemeParams} {L : ℕ} {s : MaskSlot}
    (hs : s.Valid P L) {i : ℕ} (hi : i < L) (hne : i ≠ s.layer)
    (kept : Bool) (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) :
    drawMaskHybridLayer P (s.stepCut P kept) M Nm i = drawMaskAuxLayer P s M Nm i := by
  unfold drawMaskHybridLayer drawMaskAuxLayer drawMaskLayer
  rw [drawHybridKeyBits_stepCut_eq hs hi]
  congr 1
  funext bits
  have hkeys : ((List.range P.Gamma).mapM fun h =>
      drawMaskHybridTransition P i h (s.stepCut P kept) (Nm i h) (Nm i (h + 1))) =
      (List.range P.Gamma).mapM (fun h => if i = s.layer ∧ h = s.transition then
        drawMaskAuxTransition P s (Nm i h) (Nm i (h + 1)) else
        drawMaskHybridTransition P i h (s.index P) (Nm i h) (Nm i (h + 1))) := by
    apply listMapM_congr
    intro h hh
    simp only [hne, false_and, ↓reduceIte]
    exact drawMaskHybridTransition_other hs hi (List.mem_range.mp hh) (.inl hne) kept _ _
  rw [hkeys]

set_option maxRecDepth 1024 in
private theorem exactEval_drawMaskHybridLayer_selected (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L) [NeZero (s.prime (S.prm n))] (kept : Bool)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) :
    let P := S.prm n
    let x := fun j => (decExp (Nm s.layer s.transition) P.toTransitionParams.Q).testBit j
    DrawComp.exactEval (drawMaskHybridLayer P (s.stepCut P kept) M Nm s.layer) =
      (maskChallengeLaw P s kept (maskShift P.t x)).bind fun z =>
        (DrawComp.exactEval (drawMaskAuxLayer P s M Nm s.layer)).map (patchMaskLayer s z) := by
  dsimp only
  let P := S.prm n
  let i := s.layer
  let μ := maskChallengeLaw P s kept (maskShift P.t
    (fun j => (decExp (Nm i s.transition) P.toTransitionParams.Q).testBit j))
  let bits := drawHybridKeyBits P i (s.index P) (Nm i 0) fun j => (decExpOne (M i)).testBit j
  let f (h : ℕ) := drawMaskHybridTransition P i h (s.stepCut P kept) (Nm i h) (Nm i (h + 1))
  let g (h : ℕ) := if i = s.layer ∧ h = s.transition then
    drawMaskAuxTransition P s (Nm i h) (Nm i (h + 1)) else
    drawMaskHybridTransition P i h (s.index P) (Nm i h) (Nm i (h + 1))
  have hg : g s.transition = drawMaskAuxTransition P s (Nm i s.transition) (Nm i (s.transition + 1)) := by
    simp only [g, i, true_and, ↓reduceIte]
  have hlocal : DrawComp.exactEval (f s.transition) =
      μ.bind (fun z => (DrawComp.exactEval (g s.transition)).map (patchMaskTransition s z)) := by
    rw [hg]
    exact exactEval_drawMaskHybridTransition_selected hSamplers S n L hTests s hs kept _ _
  have hrest : ∀ h < P.Gamma, h ≠ s.transition → f h = g h := by
    intro h hh hne
    simp only [f, g, hne, and_false, ↓reduceIte]
    exact drawMaskHybridTransition_other hs hs.1 hh (.inr hne) kept _ _
  unfold drawMaskHybridLayer drawMaskAuxLayer drawMaskLayer
  rw [drawHybridKeyBits_stepCut_eq hs hs.1]
  simp only [exactEval_bind, exactEval_pure]
  rw [exactEval_range_mapM_factor_modify _ _ f g μ (patchMaskTransition s) hlocal hrest]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map]
  rw [PMF.bind_comm (DrawComp.exactEval bits) μ]
  simp only [patchMaskLayer, Function.comp_def, g, i, true_and]
  rfl

/-- Form the encoded view data from a completed set of layers. -/
def maskHybridViewAt (P : SchemeParams) (L : ℕ) (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ)
    (challenge : ℕ) (layers : List (List ℕ × List TransitionData)) : View :=
  { pk := .modulus (M 0)
    evk := .key
      { boundary := (List.range (L + 1)).map M
        inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
        keyBits := layers.map Prod.fst
        transitions := layers.map Prod.snd }
    challenge := writeBits (4 * P.t) challenge }

private theorem patchMaskView_maskHybridViewAt (P : SchemeParams) (L : ℕ) (s : MaskSlot)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) (c : ℕ) (layers : List (List ℕ × List TransitionData))
    (z : MaskOutput) :
    patchMaskView (maskHybridViewAt P L M Nm c layers) s z.1 z.2 =
      maskHybridViewAt P L M Nm c (layers.modify s.layer (patchMaskLayer s z)) := by
  have hbits : (layers.modify s.layer (patchMaskLayer s z)).map Prod.fst = layers.map Prod.fst := by
    rw [map_modify_of_comm layers s.layer (patchMaskLayer s z) Prod.fst id (fun _ => rfl),
      List.modify_id]
  have hkeys := map_modify_of_comm layers s.layer (patchMaskLayer s z) Prod.snd
    (fun layer => layer.modify s.transition (patchMaskTransition s z)) (fun _ => rfl)
  simp only [maskHybridViewAt, patchMaskView, hbits, hkeys]
  rfl

/-- Auxiliary view conditional on the table of sampled moduli. -/
noncomputable def drawMaskAuxAt (P : SchemeParams) (L : ℕ) (b : Bool) (s : MaskSlot)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) : DrawComp View := do
  let challenge ← drawHybridEncrypt true P.t (M 0)
    (if b then ((M 0 / 2 : ℕ) : ℤ) else 0)
  let layers ← (List.range L).mapM (drawMaskAuxLayer P s M Nm)
  pure (maskHybridViewAt P L M Nm challenge layers)

private noncomputable def drawMaskHybridAt (P : SchemeParams) (L : ℕ) (b : Bool) (cut : ℕ)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) : DrawComp View := do
  let challenge ← drawHybridEncrypt (decide (0 < cut)) P.t (M 0)
    (if b then ((M 0 / 2 : ℕ) : ℤ) else 0)
  let layers ← (List.range L).mapM (drawMaskHybridLayer P cut M Nm)
  pure (maskHybridViewAt P L M Nm challenge layers)

private theorem exactEval_drawMaskHybridAt (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L) [NeZero (s.prime (S.prm n))] (b kept : Bool)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) :
    let P := S.prm n
    let x := fun j => (decExp (Nm s.layer s.transition) P.toTransitionParams.Q).testBit j
    DrawComp.exactEval (drawMaskHybridAt P L b (s.stepCut P kept) M Nm) =
      (maskChallengeLaw P s kept (maskShift P.t x)).bind fun z =>
        (DrawComp.exactEval (drawMaskAuxAt P L b s M Nm)).map fun v => patchMaskView v s z.1 z.2 := by
  dsimp only
  let P := S.prm n
  let μ := maskChallengeLaw P s kept (maskShift P.t
    (fun j => (decExp (Nm s.layer s.transition) P.toTransitionParams.Q).testBit j))
  let c := drawHybridEncrypt true P.t (M 0) (if b then ((M 0 / 2 : ℕ) : ℤ) else 0)
  unfold drawMaskHybridAt drawMaskAuxAt
  rw [challenge_kept_at_step]
  simp only [exactEval_bind, exactEval_pure]
  rw [exactEval_range_mapM_factor_modify L s.layer _ _ μ (patchMaskLayer s)
    (exactEval_drawMaskHybridLayer_selected hSamplers S n L hTests s hs kept M Nm)
    (fun i hi hne => drawMaskHybridLayer_other hs hi hne kept M Nm)]
  simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.pure_map, patchMaskView_maskHybridViewAt]
  rw [PMF.bind_comm (DrawComp.exactEval c) μ]
  rfl

/-- Draw the auxiliary view and the source shift, leaving the mask challenge blank.
Prime exhaustion gives the fixed dummy view with a zero shift of the prescribed length. -/
noncomputable def drawMaskAux (S : LevelledSetup) (n L : ℕ) (b : Bool) (s : MaskSlot) :
    DrawComp (View × List ℕ) :=
  open Classical in
  if S.Tests n then do
    let P := S.prm n
    let bnd ← (List.range (L + 1)).mapM fun _ => drawModulus P.t (logLam n)
    let inn ← (List.range L).mapM fun _ =>
      (List.range P.Gamma).mapM fun _ => drawModulus P.t (logLam n)
    match bnd.mapM id, inn.mapM (·.mapM id) with
    | some bnd, some inn =>
      let M : ℕ → ℕ := fun i => modOf (bnd.getD i (0, 0))
      let Nm : ℕ → ℕ → ℕ := fun i h => if h < P.Gamma then modOf ((inn.getD i []).getD h (0, 0))
        else M (i + 1)
      let x := fun j => (decExp (Nm s.layer s.transition) P.toTransitionParams.Q).testBit j
      let v ← drawMaskAuxAt P L b s M Nm
      pure (v, maskShift P.t x)
    | _, _ => pure (⟨.modulus 0, .zero, List.replicate (4 * P.t) false⟩, List.replicate (4 * P.t) 0)
  else pure (⟨.empty, .empty, [b]⟩, List.replicate (4 * (S.prm n).t) 0)

/-- Each of the adjacent hybrids is sampled by drawing the auxiliary view and shift
and then supplying the corresponding independent mask challenge. -/
theorem chainHybrid_eq_maskChallenge (hSamplers : Statements.lem_samplers)
    (S : LevelledSetup) (n L : ℕ) (hTests : S.Tests n) (s : MaskSlot)
    (hs : s.Valid (S.prm n) L) [NeZero (s.prime (S.prm n))] (b kept : Bool) :
    DrawComp.exactEval (chainHybrid S n L b (s.stepCut (S.prm n) kept)) =
      (DrawComp.exactEval (drawMaskAux S n L b s)).bind fun aux =>
        (maskChallengeLaw (S.prm n) s kept aux.2).map fun z => patchMaskView aux.1 s z.1 z.2 := by
  rw [chainHybrid, drawMaskAux, ite_eq_left hTests, ite_eq_left hTests]
  simp only [exactEval_bind, PMF.bind_bind]
  apply congrArg (PMF.bind _)
  funext bnd
  apply congrArg (PMF.bind _)
  funext inn
  cases bnd.mapM id with
  | none =>
    simp only [exactEval_pure, PMF.pure_bind, patchMaskView]
    exact (PMF.map_const _ _).symm
  | some bs =>
    cases inn.mapM (·.mapM id) with
    | none =>
      simp only [exactEval_pure, PMF.pure_bind, patchMaskView]
      exact (PMF.map_const _ _).symm
    | some ins =>
      simp only [exactEval_bind, exactEval_pure, PMF.bind_bind, PMF.pure_bind]
      let P := S.prm n
      let M := fun i => modOf (bs.getD i (0, 0))
      let Nm := fun i h => if h < P.Gamma then modOf ((ins.getD i []).getD h (0, 0)) else M (i + 1)
      let μ := maskChallengeLaw P s kept (maskShift P.t
        (fun j => (decExp (Nm s.layer s.transition) P.toTransitionParams.Q).testBit j))
      trans μ.bind (fun z => (DrawComp.exactEval (drawMaskAuxAt P L b s M Nm)).map
        fun v => patchMaskView v s z.1 z.2)
      · have hLaw := exactEval_drawMaskHybridAt hSamplers S n L hTests s hs b kept M Nm
        simp only [drawMaskHybridAt, maskHybridViewAt, exactEval_bind, exactEval_pure, M, Nm] at hLaw
        exact hLaw
      · simp only [PMF.map]
        apply PMF.bind_comm

end LevelledHE.Lib.Security

end
