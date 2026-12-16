module

public import LevelledHE.Lib.Security.PaillierStepTable

/-! The chain body with an explicit ciphertext rule and separate public and private modulus reads. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepBody.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

/-- The plaintext of a clean bit ciphertext, as a natural number. -/
def halfTurn (N : ℕ) (b : Bool) : ℕ := if b then N / 2 else 0

private theorem halfTurn_cast (N : ℕ) (b : Bool) :
    ((halfTurn N b : ℕ) : ℤ) = if b then ((N / 2 : ℕ) : ℤ) else 0 := by
  cases b <;> rfl

/-- A ciphertext rule is called with a slot, the receiving modulus, and the plaintext. -/
abbrev CipherRule := PaillierSlot → ℕ → ℕ → DrawComp ℕ

def drawBodyKeyBits (P : SchemeParams) (i N : ℕ) (x : ℕ → Bool) (cipher : CipherRule) :
    DrawComp (List ℕ) :=
  (List.range (4 * P.t)).mapM fun j => cipher (.keyBit i j) N (halfTurn N (x j))

noncomputable def drawBodyMonomials (P : SchemeParams) (i h N : ℕ) (f : List (List ℕ))
    (cipher : CipherRule) : DrawComp (List ℕ) :=
  (monomialSets P.toTransitionParams).zipIdx.mapM fun p =>
    cipher (.monomial i h p.2) N (monomialValue P.toTransitionParams f p.1)

noncomputable def drawBodyTransition (P : SchemeParams) (i h cut N N' : ℕ)
    (x : ℕ → Bool) (cipher : CipherRule) : DrawComp TransitionData := do
  let m ← drawHybridMasked P i h cut x
  let mons ← drawBodyMonomials P i h N' m.2.1 cipher
  pure ⟨N, N', m.1, m.2.2, mons⟩

noncomputable def drawBodyLayer (P : SchemeParams) (i cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (cipher : CipherRule) :
    DrawComp (List ℕ × List TransitionData) := do
  let Nm := fun h => pub (transitionModulusPlace P i h)
  let keyBits ← drawBodyKeyBits P i (Nm 0)
    (fun j => (decExpOne (priv (.boundary i))).testBit j) cipher
  let keys ← (List.range P.Gamma).mapM fun h =>
    drawBodyTransition P i h cut (Nm h) (Nm (h + 1))
      (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j) cipher
  pure (keyBits, keys)

/-- With a successful table, draw the challenge and all layers using the supplied ciphertext rule. -/
noncomputable def drawPaillierBody (P : SchemeParams) (L : ℕ) (b : Bool) (cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (cipher : CipherRule) : DrawComp View := do
  let M := fun i => pub (.boundary i)
  let Nm := fun i h => pub (transitionModulusPlace P i h)
  let challenge ← cipher .challenge (M 0) (halfTurn (M 0) b)
  let layers ← (List.range L).mapM fun i => drawBodyLayer P i cut pub priv cipher
  pure
    { pk := .modulus (M 0)
      evk := .key
        { boundary := (List.range (L + 1)).map M
          inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
          keyBits := layers.map Prod.fst
          transitions := layers.map Prod.snd }
      challenge := writeBits (4 * P.t) challenge }

/-- Use the ordinary or uniform branch specified by the exact chain cut. -/
noncomputable def ordinaryCipherRule (P : SchemeParams) (cut : ℕ) : CipherRule :=
  fun loc N m => drawHybridEncrypt (decide (loc.index P < cut)) P.t N (m : ℤ)

/-- Switch out the single distinguished ciphertext while keeping the prefix unchanged. -/
noncomputable def paillierCipherRule (P : SchemeParams) (s : PaillierSlot)
    (selected : ℕ → ℕ → DrawComp ℕ) : CipherRule :=
  fun loc N m => if loc = s then selected N m else ordinaryCipherRule P (s.index P) loc N m

theorem drawPaillierBody_ordinary (P : SchemeParams) (L : ℕ) (b : Bool) (cut : ℕ)
    (pub : ModulusPlace → ℕ) :
    drawPaillierBody P L b cut pub pub (ordinaryCipherRule P cut) = (do
      let M := fun i => pub (.boundary i)
      let Nm := fun i h => pub (transitionModulusPlace P i h)
      let challenge ← drawHybridEncrypt (decide (0 < cut)) P.t (M 0)
        (if b then ((M 0 / 2 : ℕ) : ℤ) else 0)
      let layers ← (List.range L).mapM fun i => do
        let keyBits ← drawHybridKeyBits P i cut (Nm i 0) fun j => (decExpOne (M i)).testBit j
        let keys ← (List.range P.Gamma).mapM fun h => do
          let m ← drawHybridMasked P i h cut fun j => (decExp (Nm i h) P.toTransitionParams.Q).testBit j
          let mons ← drawHybridMonomials P i h cut (Nm i (h + 1)) m.2.1
          pure (⟨Nm i h, Nm i (h + 1), m.1, m.2.2, mons⟩ : TransitionData)
        pure (keyBits, keys)
      pure
        { pk := .modulus (M 0)
          evk := .key
            { boundary := (List.range (L + 1)).map M
              inner := (List.range L).map fun i => (List.range P.Gamma).map (Nm i)
              keyBits := layers.map Prod.fst
              transitions := layers.map Prod.snd }
          challenge := writeBits (4 * P.t) challenge }) := by
  simp only [drawPaillierBody, drawBodyLayer, drawBodyKeyBits, drawBodyTransition, drawBodyMonomials,
    ordinaryCipherRule, PaillierSlot.index, halfTurn_cast, drawHybridKeyBits, drawHybridMonomials]
  congr 1
  funext c
  congr 1
  refine listMapM_congr _ fun i _ => ?_
  congr 1
  funext keyBits
  congr 1
  refine listMapM_congr _ fun h hh => ?_
  simp only [transitionModulusPlace, ite_eq_left (List.mem_range.mp hh)]
  rfl

/-- Read a physical modulus from the successful factor tables. -/
def rawTableModulus (boundary : List (ℕ × ℕ)) (inner : List (List (ℕ × ℕ))) :
    ModulusPlace → ℕ
  | .boundary i => modOf (boundary.getD i (0, 0))
  | .inner i h => modOf ((inner.getD i []).getD h (0, 0))

theorem rawTableModulus_boundary (i : ℕ)
    (boundary : List (ℕ × ℕ)) (inner : List (List (ℕ × ℕ))) :
    rawTableModulus boundary inner (.boundary i) = modOf (boundary.getD i (0, 0)) := rfl

theorem rawTableModulus_transition (P : SchemeParams) (i h : ℕ)
    (boundary : List (ℕ × ℕ)) (inner : List (List (ℕ × ℕ))) :
    rawTableModulus boundary inner (transitionModulusPlace P i h) =
      if h < P.Gamma then modOf ((inner.getD i []).getD h (0, 0))
      else modOf (boundary.getD (i + 1) (0, 0)) := by
  unfold transitionModulusPlace
  split <;> rfl

/-- The clear and exhausted branches of the chain do not draw a ciphertext. -/
theorem chainHybrid_eq_drawPaillierBody (S : LevelledSetup) (n L : ℕ) (b : Bool) (cut : ℕ) :
    chainHybrid S n L b cut =
      open Classical in
      if S.Tests n then do
        let P := S.prm n
        let p := drawModulus P.t (logLam n)
        let raw ← drawModulusTable L P.Gamma (.boundary 0) p p
        match raw.1.mapM id, raw.2.mapM (·.mapM id) with
        | some boundary, some inner =>
          let pub := rawTableModulus boundary inner
          drawPaillierBody P L b cut pub pub (ordinaryCipherRule P cut)
        | _, _ => pure ⟨.modulus 0, .zero, List.replicate (4 * P.t) false⟩
      else pure ⟨.empty, .empty, [if 0 < cut then b else false]⟩ := by
  classical
  simp only [chainHybrid, drawModulusTable_same, bind_assoc, pure_bind]
  split
  · congr 1
    funext rawBoundary
    congr 1
    funext rawInner
    cases hb : rawBoundary.mapM id with
    | none => rfl
    | some boundary =>
      cases hi : rawInner.mapM (·.mapM id) with
      | none => rfl
      | some inner =>
        dsimp only
        rw [drawPaillierBody_ordinary]
        simp only [LevelledSetup.tp, rawTableModulus_transition, rawTableModulus_boundary]
  · rfl

private theorem drawPaillierBody_congr_slots (P : SchemeParams) (L : ℕ) (b : Bool)
    (cut cut' : ℕ) (pub priv priv' : ModulusPlace → ℕ) (cipher cipher' : CipherRule)
    (hChallenge : cipher .challenge (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b) =
      cipher' .challenge (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b))
    (hBit : ∀ i j, i < L → j < 4 * P.t →
      let N := pub (transitionModulusPlace P i 0)
      cipher (.keyBit i j) N (halfTurn N ((decExpOne (priv (.boundary i))).testBit j)) =
        cipher' (.keyBit i j) N (halfTurn N ((decExpOne (priv' (.boundary i))).testBit j)))
    (hMask : ∀ i h, i < L → h < P.Gamma →
      drawHybridMasked P i h cut (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j) =
      drawHybridMasked P i h cut' (fun j => (decExp (priv' (.inner i h)) P.toTransitionParams.Q).testBit j))
    (hMon : ∀ i h j, i < L → h < P.Gamma → j < (monomialSets P.toTransitionParams).length →
      ∀ N m, cipher (.monomial i h j) N m = cipher' (.monomial i h j) N m) :
    drawPaillierBody P L b cut pub priv cipher = drawPaillierBody P L b cut' pub priv' cipher' := by
  simp only [drawPaillierBody]
  rw [hChallenge]
  congr 1
  funext c
  congr 1
  refine listMapM_congr _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  simp only [drawBodyLayer, drawBodyKeyBits]
  rw [listMapM_congr (List.range (4 * P.t)) fun j hj => hBit i j hi' (List.mem_range.mp hj)]
  congr 1
  funext keyBits
  congr 1
  refine listMapM_congr _ fun h hh => ?_
  have hh' := List.mem_range.mp hh
  unfold drawBodyTransition drawBodyMonomials
  rw [hMask i h hi' hh']
  congr 1
  funext m
  congr 1
  refine listMapM_congr _ fun p hp => ?_
  have hj : p.2 < (monomialSets P.toTransitionParams).length := by
    simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hp
  exact hMon i h p.2 hi' hh' hj _ _

/-- The body never needs the selected factors. Its public modulus arguments are preserved. -/
theorem drawPaillierBody_erase_private (P : SchemeParams) (L : ℕ) (b : Bool)
    (s : PaillierSlot) (hs : s.Valid P L)
    (pub priv priv' : ModulusPlace → ℕ) (selected : ℕ → ℕ → DrawComp ℕ)
    (hPriv : ∀ place, place ≠ paillierModulusPlace P s → priv place = priv' place) :
    drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s selected) =
      drawPaillierBody P L b (s.index P) pub priv' (paillierCipherRule P s selected) := by
  apply drawPaillierBody_congr_slots
  · rfl
  · intro i j _ _
    by_cases h : paillierModulusPlace P s = .boundary i
    · have hafter := keyBit_after_paillier_of_same_place P (j := j) hs h
      have hne : PaillierSlot.keyBit i j ≠ s := by
        intro he
        have he' := congrArg (PaillierSlot.index P) he
        change keyBitSlot P i j = s.index P at he'
        omega
      simp only [paillierCipherRule, ite_eq_right hne, ordinaryCipherRule,
        show (PaillierSlot.keyBit i j).index P = keyBitSlot P i j from rfl,
        Nat.not_lt.mpr hafter.le, decide_false, drawHybridEncrypt, Bool.false_eq_true, ite_false]
    · rw [hPriv _ (Ne.symm h)]
  · intro i h _ _
    by_cases hp : paillierModulusPlace P s = .inner i h
    · unfold drawHybridMasked
      congr 1
      refine listMapM_congr _ fun r _ => ?_
      have hafter := mask_after_paillier_of_same_place P (j := r.2) hs hp
      simp only [Nat.not_lt.mpr hafter.le, decide_false, drawHybridMask, Bool.false_eq_true, ite_false]
    · rw [hPriv _ (Ne.symm hp)]
  · intros
    rfl

private theorem ordinaryCipherRule_at_paillier (P : SchemeParams) (L : ℕ) {s : PaillierSlot}
    (hs : s.Valid P L) (real : Bool) (loc : PaillierSlot) (hloc : loc.Valid P L) (N m : ℕ) :
    ordinaryCipherRule P (s.index P + (if real then 1 else 0)) loc N m =
      paillierCipherRule P s (fun N m => drawHybridEncrypt real P.t N (m : ℤ)) loc N m := by
  by_cases he : loc = s
  · subst loc
    cases real <;> simp [ordinaryCipherRule, paillierCipherRule]
  · simp only [paillierCipherRule, ite_eq_right he, ordinaryCipherRule]
    cases real with
    | false => rfl
    | true =>
      simp only [ite_true]
      rw [decide_eq_decide.mpr (paillier_kept_eq_of_ne P hs hloc he)]

/-- Only the selected ciphertext's rule changes between the adjacent cuts. -/
theorem drawPaillierBody_adjacent (P : SchemeParams) (L : ℕ) (b : Bool)
    (s : PaillierSlot) (hs : s.Valid P L) (real : Bool) (pub priv : ModulusPlace → ℕ) :
    let cut := s.index P + (if real then 1 else 0)
    drawPaillierBody P L b cut pub priv (ordinaryCipherRule P cut) =
      drawPaillierBody P L b (s.index P) pub priv
        (paillierCipherRule P s (fun N m => drawHybridEncrypt real P.t N (m : ℤ))) := by
  dsimp only
  apply drawPaillierBody_congr_slots
  · exact ordinaryCipherRule_at_paillier P L hs real .challenge trivial _ _
  · intro i j hi hj
    exact ordinaryCipherRule_at_paillier P L hs real (.keyBit i j) ⟨hi, hj⟩ _ _
  · intro i h hi hh
    cases real with
    | false => rfl
    | true =>
      unfold drawHybridMasked
      congr 1
      refine listMapM_congr _ fun r hr => ?_
      have hj : r.2 < (rList P.toTransitionParams).length := by
        simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hr
      have he : maskSlot P i h r.2 < s.index P + 1 ↔ maskSlot P i h r.2 < s.index P :=
        mask_kept_eq_at_paillier P (m := ⟨i, h, r.2⟩) hs ⟨hi, hh, hj⟩
      simp only [ite_true, decide_eq_decide.mpr he]
  · intro i h j hi hh hj
    exact ordinaryCipherRule_at_paillier P L hs real (.monomial i h j) ⟨hi, hh, hj⟩

end LevelledHE.Lib.Security

end
