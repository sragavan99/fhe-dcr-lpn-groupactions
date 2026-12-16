module

public import LevelledHE.Lib.Security.Capped
import Mathlib.Data.List.Enum

/-!
# Exact chain hybrids

A cut retains precisely the values before it. All values after the cut use the
same modulus or field but fresh uniform draws of their output types.
-/

/-! Adapted from the first version’s `Lib/Secure/ExactHybrid.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib Lib.Secure

/-- Number of masked exponents and ciphertexts in a transition key. -/
noncomputable def transitionSlots (P : SchemeParams) : ℕ :=
  (rList P.toTransitionParams).length + (monomialSets P.toTransitionParams).length

/-- Number of replaceable values per KeyGen layer in the chain order. -/
noncomputable def layerSlots (P : SchemeParams) : ℕ :=
  4 * P.t + P.Gamma * transitionSlots P

/-- Number of replaceable values, including the challenge ciphertext. -/
noncomputable def chainSlots (P : SchemeParams) (L : ℕ) : ℕ :=
  1 + L * layerSlots P

/-- Zero-based chain index for one encrypted key bit. -/
noncomputable def keyBitSlot (P : SchemeParams) (i j : ℕ) : ℕ :=
  1 + i * layerSlots P + j

/-- Zero-based index of the first masked exponent of a transition. -/
noncomputable def transitionStart (P : SchemeParams) (i h : ℕ) : ℕ :=
  1 + i * layerSlots P + 4 * P.t + h * transitionSlots P

/-- Zero-based chain index for one masked exponent. -/
noncomputable def maskSlot (P : SchemeParams) (i h j : ℕ) : ℕ :=
  transitionStart P i h + j

/-- Zero-based chain index for one encrypted monomial. -/
noncomputable def monomialSlot (P : SchemeParams) (i h j : ℕ) : ℕ :=
  transitionStart P i h + (rList P.toTransitionParams).length + j

theorem chainSlots_pos (P : SchemeParams) (L : ℕ) : 0 < chainSlots P L := by
  simp [chainSlots]

private theorem index_in_layer_lt (P : SchemeParams) {L i off : ℕ}
    (hi : i < L) (hoff : off < layerSlots P) :
    1 + i * layerSlots P + off < chainSlots P L := by
  have hs := Nat.mul_le_mul_right (layerSlots P) (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at hs
  unfold chainSlots
  omega

private theorem index_in_transition_lt (P : SchemeParams) {L i h off : ℕ}
    (hi : i < L) (hh : h < P.Gamma) (hoff : off < transitionSlots P) :
    transitionStart P i h + off < chainSlots P L := by
  have hs := Nat.mul_le_mul_right (transitionSlots P) (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at hs
  have hle : 4 * P.t + h * transitionSlots P + off < layerSlots P := by
    unfold layerSlots
    omega
  simpa only [transitionStart, Nat.add_assoc] using index_in_layer_lt P hi hle

theorem keyBitSlot_lt (P : SchemeParams) {L i j : ℕ} (hi : i < L) (hj : j < 4 * P.t) :
    keyBitSlot P i j < chainSlots P L :=
  index_in_layer_lt P hi (hj.trans_le (Nat.le_add_right _ _))

theorem maskSlot_lt (P : SchemeParams) {L i h j : ℕ} (hi : i < L) (hh : h < P.Gamma)
    (hj : j < (rList P.toTransitionParams).length) :
    maskSlot P i h j < chainSlots P L :=
  index_in_transition_lt P hi hh (hj.trans_le (Nat.le_add_right _ _))

theorem monomialSlot_lt (P : SchemeParams) {L i h j : ℕ} (hi : i < L) (hh : h < P.Gamma)
    (hj : j < (monomialSets P.toTransitionParams).length) :
    monomialSlot P i h j < chainSlots P L := by
  simpa only [monomialSlot, Nat.add_assoc] using
    index_in_transition_lt P hi hh (Nat.add_lt_add_left hj (rList P.toTransitionParams).length)

private theorem length_le_sum_map {α : Type} (xs : List α) (f : α → ℕ)
    (h : ∀ a ∈ xs, 1 ≤ f a) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The number of hybrid steps is at most the capped draw count. -/
theorem chainSlots_le_chainDrawBudget (P : SchemeParams) (L : ℕ) :
    chainSlots P L ≤ chainDrawBudget P L := by
  have hR : (rList P.toTransitionParams).length ≤ maskedDrawBudget P := by
    unfold maskedDrawBudget
    refine length_le_sum_map _ _ fun r _ => ?_
    have hd : 0 < P.d r := by simp only [SchemeParams.d]; omega
    exact Nat.mul_pos (by omega) hd
  have hT : transitionSlots P ≤ maskedDrawBudget P + (monomialSets P.toTransitionParams).length :=
    Nat.add_le_add_right hR _
  have hL : layerSlots P ≤
      4 * P.t + P.Gamma * (maskedDrawBudget P + (monomialSets P.toTransitionParams).length) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hT) _
  have hchain := Nat.add_le_add_left (Nat.mul_le_mul_left L hL) 1
  exact hchain.trans (Nat.le_add_left _ _)

/-- Draw a ciphertext at a kept position, and a uniform unit at a replaced position. -/
noncomputable def drawHybridEncrypt (kept : Bool) (t N : ℕ) (μ : ℤ) : DrawComp ℕ :=
  if kept then drawEncrypt t N μ else drawUnit t N

/-- Draw the real matrix and capped mask for a prime, or omit the secret mask and
draw an independent uniform output vector. The real matrix is drawn in both branches. -/
noncomputable def drawHybridMask (P : SchemeParams) (r : ℕ) (x : ℕ → Bool) (kept : Bool) :
    DrawComp (List (List ℕ) × List ℕ × List ℕ) := do
  let A ← (List.range (4 * P.t)).mapM fun _ => (List.range (P.d r)).mapM fun _ =>
    drawField P.t r
  if kept then
    let f ← (List.range (P.d r)).mapM fun _ => drawNoise P.t r (tauExp P r)
    let f := capMask (P.w r) f
    pure (A, f, maskedExponent P.t r A f x)
  else
    let u ← (List.range (4 * P.t)).mapM fun _ => drawField P.t r
    pure (A, List.replicate (P.d r) 0, u)

/-- Collect the masked exponents of a transition, keeping the prefix selected by the cut. -/
noncomputable def drawHybridMasked (P : SchemeParams) (i h cut : ℕ) (x : ℕ → Bool) :
    DrawComp (List (List (List ℕ)) × List (List ℕ) × List (List ℕ)) := do
  let rows ← (rList P.toTransitionParams).zipIdx.mapM fun r =>
    drawHybridMask P r.1 x (decide (maskSlot P i h r.2 < cut))
  pure (rows.map (·.1), rows.map (·.2.1), rows.map (·.2.2))

/-- Collect the monomial encryptions of a transition, keeping the prefix selected by the cut. -/
noncomputable def drawHybridMonomials (P : SchemeParams) (i h cut N : ℕ) (f : List (List ℕ)) :
    DrawComp (List ℕ) :=
  (monomialSets P.toTransitionParams).zipIdx.mapM fun p =>
    drawHybridEncrypt (decide (monomialSlot P i h p.2 < cut)) P.t N
      (monomialValue P.toTransitionParams f p.1)

/-- Collect the key bits of a layer, keeping the prefix selected by the cut. -/
noncomputable def drawHybridKeyBits (P : SchemeParams) (i cut N : ℕ) (x : ℕ → Bool) :
    DrawComp (List ℕ) :=
  (List.range (4 * P.t)).mapM fun j =>
    drawHybridEncrypt (decide (keyBitSlot P i j < cut)) P.t N
      (if x j then ((N / 2 : ℕ) : ℤ) else 0)

/-- Draw the chain in the paper's order, using uniform replacements at and after the cut. -/
noncomputable def chainHybrid (S : LevelledSetup) (n L : ℕ) (b : Bool) (cut : ℕ) :
    DrawComp View :=
  open Classical in
  if S.Tests n then do
    let P := S.prm n
    let π := S.tp n
    let bnd ← (List.range (L + 1)).mapM fun _ => drawModulus P.t (logLam n)
    let inn ← (List.range L).mapM fun _ =>
      (List.range P.Gamma).mapM fun _ => drawModulus P.t (logLam n)
    match bnd.mapM id, inn.mapM (·.mapM id) with
    | some bnd, some inn =>
      let M : ℕ → ℕ := fun i => modOf (bnd.getD i (0, 0))
      let Nm : ℕ → ℕ → ℕ := fun i h => if h < P.Gamma then modOf ((inn.getD i []).getD h (0, 0))
        else M (i + 1)
      let challenge ← drawHybridEncrypt (decide (0 < cut)) P.t (M 0)
        (if b then ((M 0 / 2 : ℕ) : ℤ) else 0)
      let layers ← (List.range L).mapM fun i => do
        let keyBits ← drawHybridKeyBits P i cut (Nm i 0) fun j => (decExpOne (M i)).testBit j
        let keys ← (List.range P.Gamma).mapM fun h => do
          let m ← drawHybridMasked P i h cut fun j => (decExp (Nm i h) π.Q).testBit j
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
          challenge := writeBits (4 * P.t) challenge }
    | _, _ => pure ⟨.modulus 0, .zero, List.replicate (4 * P.t) false⟩
  else pure ⟨.empty, .empty, [if 0 < cut then b else false]⟩

/-- The encoded exact view at a given cut. -/
noncomputable def chainHybridWord (S : LevelledSetup) (n L : ℕ) (b : Bool) (cut : ℕ) :
    PMF (List Bool) :=
  (DrawComp.exactEval (chainHybrid S n L b cut)).map encodeView

/-- The first hybrid hides the challenge bit. -/
theorem chainHybrid_zero (S : LevelledSetup) (n L : ℕ) :
    chainHybrid S n L false 0 = chainHybrid S n L true 0 := by
  simp only [chainHybrid, Nat.lt_irrefl, decide_false, drawHybridEncrypt, Bool.false_eq_true,
    ↓reduceIte]

/-- The first exact encoded hybrid is common to both challenge bits. -/
theorem chainHybridWord_zero (S : LevelledSetup) (n L : ℕ) :
    chainHybridWord S n L false 0 = chainHybridWord S n L true 0 := by
  rw [chainHybridWord, chainHybridWord, chainHybrid_zero]

private theorem mapM_eq_of_mem {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (xs : List α) {f g : α → m β} (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem mapM_zipIdx_ignore {m : Type → Type} [Monad m] [LawfulMonad m] {α β : Type}
    (xs : List α) (f : α → m β) : xs.zipIdx.mapM (fun x => f x.1) = xs.mapM f := by
  change xs.zipIdx.mapM (f ∘ Prod.fst) = _
  rw [← List.mapM_map, List.zipIdx_map_fst]

private theorem drawHybridKeyBits_all (P : SchemeParams) (L i N : ℕ) (x : ℕ → Bool) (hi : i < L) :
    drawHybridKeyBits P i (chainSlots P L) N x = drawKeyBits P.t N x := by
  unfold drawHybridKeyBits drawKeyBits
  refine mapM_eq_of_mem _ fun j hj => ?_
  rw [show decide (keyBitSlot P i j < chainSlots P L) = true from
    decide_eq_true (keyBitSlot_lt P hi (List.mem_range.mp hj))]
  simp only [drawHybridEncrypt, drawCleanBit, ↓reduceIte]

private theorem drawHybridMasked_all (P : SchemeParams) (L i h : ℕ) (x : ℕ → Bool)
    (hi : i < L) (hh : h < P.Gamma) :
    drawHybridMasked P i h (chainSlots P L) x = drawMasked P x := by
  let π := P.toTransitionParams
  have hm : (rList π).zipIdx.mapM (fun r =>
      drawHybridMask P r.1 x (decide (maskSlot P i h r.2 < chainSlots P L))) =
      (rList π).mapM (fun r => drawHybridMask P r x true) := by
    rw [← mapM_zipIdx_ignore (rList π) (fun r => drawHybridMask P r x true)]
    refine mapM_eq_of_mem _ fun r hr => ?_
    have hj : r.2 < (rList π).length := by
      simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hr
    rw [show decide (maskSlot P i h r.2 < chainSlots P L) = true from
      decide_eq_true (maskSlot_lt P hi hh hj)]
  unfold drawHybridMasked drawMasked
  rw [hm]
  simp only [drawHybridMask, ↓reduceIte]
  rfl

private theorem drawHybridMonomials_all (P : SchemeParams) (L i h N : ℕ) (f : List (List ℕ))
    (hi : i < L) (hh : h < P.Gamma) :
    drawHybridMonomials P i h (chainSlots P L) N f = drawMonomials P.toTransitionParams N f := by
  unfold drawHybridMonomials drawMonomials
  rw [← mapM_zipIdx_ignore (monomialSets P.toTransitionParams)
    (fun I => drawEncrypt P.toTransitionParams.t N (monomialValue P.toTransitionParams f I))]
  refine mapM_eq_of_mem _ fun p hp => ?_
  have hj : p.2 < (monomialSets P.toTransitionParams).length := by
    simpa only [Nat.add_zero] using List.snd_lt_of_mem_zipIdx hp
  rw [show decide (monomialSlot P i h p.2 < chainSlots P L) = true from
    decide_eq_true (monomialSlot_lt P hi hh hj)]
  simp only [drawHybridEncrypt, ↓reduceIte]
  rfl

private theorem chainHybrid_layers_all (P : SchemeParams) (L : ℕ)
    (M : ℕ → ℕ) (Nm : ℕ → ℕ → ℕ) :
    ((List.range L).mapM fun i => do
        let keyBits ← drawHybridKeyBits P i (chainSlots P L) (Nm i 0)
          fun j => (decExpOne (M i)).testBit j
        let keys ← (List.range P.Gamma).mapM fun h => do
          let m ← drawHybridMasked P i h (chainSlots P L)
            fun j => (decExp (Nm i h) P.toTransitionParams.Q).testBit j
          let mons ← drawHybridMonomials P i h (chainSlots P L) (Nm i (h + 1)) m.2.1
          pure (⟨Nm i h, Nm i (h + 1), m.1, m.2.2, mons⟩ : TransitionData)
        pure (keyBits, keys)) =
    ((List.range L).mapM fun i => do
        let keyBits ← drawKeyBits P.t (Nm i 0) fun j => (decExpOne (M i)).testBit j
        let keys ← (List.range P.Gamma).mapM fun h => do
          let m ← drawMasked P fun j => (decExp (Nm i h) P.toTransitionParams.Q).testBit j
          let mons ← drawMonomials P.toTransitionParams (Nm i (h + 1)) m.2.1
          pure (⟨Nm i h, Nm i (h + 1), m.1, m.2.2, mons⟩ : TransitionData)
        pure (keyBits, keys)) := by
  refine mapM_eq_of_mem _ fun i hi => ?_
  have hi' := List.mem_range.mp hi
  rw [drawHybridKeyBits_all _ _ _ _ _ hi']
  congr 1
  funext kb
  congr 1
  refine mapM_eq_of_mem _ fun h hh => ?_
  have hh' := List.mem_range.mp hh
  rw [drawHybridMasked_all _ _ _ _ _ hi' hh']
  congr 1
  funext m
  rw [drawHybridMonomials_all _ _ _ _ _ _ hi' hh']

/-- Retaining every position gives the chain view with its original sampling program. -/
theorem chainHybrid_all (S : LevelledSetup) (n L : ℕ) (b : Bool) :
    chainHybrid S n L b (chainSlots (S.prm n) L) = S.chainView n L b := by
  unfold chainHybrid LevelledSetup.chainView
  by_cases hT : S.Tests n
  · simp only [ite_eq_left hT, chainSlots_pos, decide_true, drawHybridEncrypt, ↓reduceIte]
    apply congrArg (Bind.bind ((List.range (L + 1)).mapM fun _ =>
      drawModulus (S.prm n).t (logLam n)))
    funext bnd
    apply congrArg (Bind.bind ((List.range L).mapM fun _ =>
      (List.range (S.prm n).Gamma).mapM fun _ => drawModulus (S.prm n).t (logLam n)))
    funext inn
    cases hb : bnd.mapM id with
    | none => rfl
    | some bs =>
      cases hi : inn.mapM (·.mapM id) with
      | none => rfl
      | some is =>
        simp only [drawCleanBit]
        apply congrArg (Bind.bind (drawEncrypt (S.prm n).t (modOf (bs.getD 0 (0, 0)))
          (if b then ((modOf (bs.getD 0 (0, 0)) / 2 : ℕ) : ℤ) else 0)))
        funext c
        simp only [LevelledSetup.tp]
        rw [chainHybrid_layers_all (S.prm n) L (fun i => modOf (bs.getD i (0, 0)))
          (fun i h => if h < (S.prm n).Gamma then modOf ((is.getD i []).getD h (0, 0))
            else modOf (bs.getD (i + 1) (0, 0)))]
  · simp only [ite_eq_right hT, chainSlots_pos, ↓reduceIte]

/-- The last exact encoded hybrid is the encoded exact chain view. -/
theorem chainHybridWord_all (S : LevelledSetup) (n L : ℕ) (b : Bool) :
    chainHybridWord S n L b (chainSlots (S.prm n) L) =
      (DrawComp.exactEval (S.chainView n L b)).map encodeView := by
  rw [chainHybridWord, chainHybrid_all]

end LevelledHE.Lib.Security

end
