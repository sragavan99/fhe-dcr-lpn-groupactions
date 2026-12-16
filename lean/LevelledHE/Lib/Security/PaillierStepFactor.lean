module

public import LevelledHE.Lib.Security.PaillierStepBody
public import Mathlib.Data.List.Sigma

/-! Reorder the selected ciphertext randomizer after sampling the rest of the view. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepFactor.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

private theorem evalWith_bind_factor_left {α β σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (p : DrawComp α) (f : α → DrawComp β) (μ : PMF σ) (q : σ → DrawComp α)
    (hp : OracleComp.evalWith o p = μ.bind fun z => OracleComp.evalWith o (q z)) :
    OracleComp.evalWith o (p >>= f) = μ.bind fun z => OracleComp.evalWith o (q z >>= f) := by
  simp only [OracleComp.evalWith_bind, hp, PMF.bind_bind]

private theorem paillierCipherRule_other (P : SchemeParams) {s loc : PaillierSlot} (h : loc ≠ s)
    (f g : ℕ → ℕ → DrawComp ℕ) (N m : ℕ) :
    paillierCipherRule P s f loc N m = paillierCipherRule P s g loc N m := by
  simp only [paillierCipherRule, ite_eq_right h]

private theorem drawBodyKeyBits_other (P : SchemeParams) (s : PaillierSlot)
    (i N : ℕ) (x : ℕ → Bool) (f g : ℕ → ℕ → DrawComp ℕ)
    (h : ∀ j, PaillierSlot.keyBit i j ≠ s) :
    drawBodyKeyBits P i N x (paillierCipherRule P s f) =
      drawBodyKeyBits P i N x (paillierCipherRule P s g) := by
  unfold drawBodyKeyBits
  exact listMapM_congr _ fun j _ => paillierCipherRule_other P (h j) _ _ _ _

private theorem drawBodyTransition_other (P : SchemeParams) (s : PaillierSlot)
    (i h cut N N' : ℕ) (x : ℕ → Bool) (f g : ℕ → ℕ → DrawComp ℕ)
    (hne : ∀ j, PaillierSlot.monomial i h j ≠ s) :
    drawBodyTransition P i h cut N N' x (paillierCipherRule P s f) =
      drawBodyTransition P i h cut N N' x (paillierCipherRule P s g) := by
  unfold drawBodyTransition
  congr 1
  funext m
  unfold drawBodyMonomials
  congr 1
  exact listMapM_congr _ fun p _ => paillierCipherRule_other P (hne p.2) _ _ _ _

private theorem drawBodyLayer_other (P : SchemeParams) (s : PaillierSlot)
    (i cut : ℕ) (pub priv : ModulusPlace → ℕ) (f g : ℕ → ℕ → DrawComp ℕ)
    (hBit : ∀ j, PaillierSlot.keyBit i j ≠ s) (hMon : ∀ h j, PaillierSlot.monomial i h j ≠ s) :
    drawBodyLayer P i cut pub priv (paillierCipherRule P s f) =
      drawBodyLayer P i cut pub priv (paillierCipherRule P s g) := by
  simp only [drawBodyLayer]
  rw [drawBodyKeyBits_other P s _ _ _ _ _ hBit]
  congr 1
  funext keyBits
  congr 1
  exact listMapM_congr _ fun h _ => drawBodyTransition_other P s _ _ _ _ _ _ _ _ (hMon h)

private theorem evalWith_keyBits_factor {σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (P : SchemeParams) (i j N : ℕ) (x : ℕ → Bool) (μ : PMF σ)
    (p : ℕ → ℕ → DrawComp ℕ) (q : σ → ℕ → ℕ → DrawComp ℕ)
    (hp : ∀ m, OracleComp.evalWith o (p N m) = μ.bind fun z => OracleComp.evalWith o (q z N m)) :
    let s := PaillierSlot.keyBit i j
    OracleComp.evalWith o (drawBodyKeyBits P i N x (paillierCipherRule P s p)) =
      μ.bind fun z => OracleComp.evalWith o (drawBodyKeyBits P i N x (paillierCipherRule P s (q z))) := by
  simp only [drawBodyKeyBits]
  apply evalWith_mapM_factor o _ List.nodup_range j
  · simpa only [paillierCipherRule, eq_self, ite_true] using hp (halfTurn N (x j))
  · intro k _ hk z
    apply paillierCipherRule_other
    intro he
    exact hk (PaillierSlot.keyBit.inj he).2

private theorem evalWith_transition_factor {σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (P : SchemeParams) (i h j cut N N' : ℕ) (x : ℕ → Bool) (μ : PMF σ)
    (hj : j < (monomialSets P.toTransitionParams).length)
    (p : ℕ → ℕ → DrawComp ℕ) (q : σ → ℕ → ℕ → DrawComp ℕ)
    (hp : ∀ m, OracleComp.evalWith o (p N' m) = μ.bind fun z => OracleComp.evalWith o (q z N' m)) :
    let s := PaillierSlot.monomial i h j
    OracleComp.evalWith o (drawBodyTransition P i h cut N N' x (paillierCipherRule P s p)) =
      μ.bind fun z => OracleComp.evalWith o
        (drawBodyTransition P i h cut N N' x (paillierCipherRule P s (q z))) := by
  classical
  simp only [drawBodyTransition]
  apply evalWith_bind_factor
  intro m
  apply evalWith_bind_factor_left
  simp only [drawBodyMonomials]
  let ms := monomialSets P.toTransitionParams
  let a : Finset (Var P.toTransitionParams) × ℕ := (ms[j]'hj, j)
  apply evalWith_mapM_factor o ms.zipIdx ((List.nodup_zipIdx_map_snd ms).of_map _) a
  · simpa only [a, paillierCipherRule, eq_self, ite_true] using hp (monomialValue _ m.2.1 a.1)
  · intro v hv hne z
    apply paillierCipherRule_other
    intro he
    have he' : v.2 = j := (PaillierSlot.monomial.inj he).2.2
    apply hne
    apply Prod.ext _ he'
    have hf := List.fst_eq_of_mem_zipIdx hv
    simpa only [a, he', Nat.sub_zero] using hf

private theorem evalWith_layer_keyBit_factor {σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (P : SchemeParams) (i j cut : ℕ) (pub priv : ModulusPlace → ℕ) (μ : PMF σ)
    (p : ℕ → ℕ → DrawComp ℕ) (q : σ → ℕ → ℕ → DrawComp ℕ)
    (hp : ∀ m, OracleComp.evalWith o (p (pub (transitionModulusPlace P i 0)) m) =
      μ.bind fun z => OracleComp.evalWith o (q z (pub (transitionModulusPlace P i 0)) m)) :
    let s := PaillierSlot.keyBit i j
    OracleComp.evalWith o (drawBodyLayer P i cut pub priv (paillierCipherRule P s p)) =
      μ.bind fun z => OracleComp.evalWith o (drawBodyLayer P i cut pub priv (paillierCipherRule P s (q z))) := by
  simp only [drawBodyLayer]
  have hsame z :
      ((List.range P.Gamma).mapM fun h =>
        drawBodyTransition P i h cut (pub (transitionModulusPlace P i h))
          (pub (transitionModulusPlace P i (h + 1)))
          (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j)
          (paillierCipherRule P (.keyBit i j) (q z))) =
      ((List.range P.Gamma).mapM fun h =>
        drawBodyTransition P i h cut (pub (transitionModulusPlace P i h))
          (pub (transitionModulusPlace P i (h + 1)))
          (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j)
          (paillierCipherRule P (.keyBit i j) p)) :=
    listMapM_congr _ fun h _ =>
      drawBodyTransition_other P (.keyBit i j) i h cut _ _ _ (q z) p (fun k he => by cases he)
  simp only [hsame]
  apply evalWith_bind_factor_left
  exact evalWith_keyBits_factor o P i j _ _ μ p q hp

private theorem evalWith_layer_monomial_factor {σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (P : SchemeParams) (i h j cut : ℕ) (pub priv : ModulusPlace → ℕ) (μ : PMF σ)
    (hj : j < (monomialSets P.toTransitionParams).length)
    (p : ℕ → ℕ → DrawComp ℕ) (q : σ → ℕ → ℕ → DrawComp ℕ)
    (hp : ∀ m, OracleComp.evalWith o (p (pub (transitionModulusPlace P i (h + 1))) m) =
      μ.bind fun z => OracleComp.evalWith o (q z (pub (transitionModulusPlace P i (h + 1))) m)) :
    let s := PaillierSlot.monomial i h j
    OracleComp.evalWith o (drawBodyLayer P i cut pub priv (paillierCipherRule P s p)) =
      μ.bind fun z => OracleComp.evalWith o (drawBodyLayer P i cut pub priv (paillierCipherRule P s (q z))) := by
  simp only [drawBodyLayer]
  have hsame z : drawBodyKeyBits P i (pub (transitionModulusPlace P i 0))
      (fun j => (decExpOne (priv (.boundary i))).testBit j)
      (paillierCipherRule P (.monomial i h j) (q z)) =
    drawBodyKeyBits P i (pub (transitionModulusPlace P i 0))
      (fun j => (decExpOne (priv (.boundary i))).testBit j)
      (paillierCipherRule P (.monomial i h j) p) :=
    drawBodyKeyBits_other P _ _ _ _ _ _ (fun j he => by cases he)
  simp only [hsame]
  apply evalWith_bind_factor
  intro keyBits
  apply evalWith_bind_factor_left
  apply evalWith_mapM_factor o _ List.nodup_range h
  · exact evalWith_transition_factor o P i h j cut _ _ _ μ hj p q hp
  · intro h' _ hh z
    apply drawBodyTransition_other
    intro j' he
    exact hh (PaillierSlot.monomial.inj he).2.1

/-- Extract independent randomness used by the ciphertext rule at the one selected position. -/
theorem evalWith_drawPaillierBody_factor {σ : Type} (o : SamplerRequest → PMF (Option ℕ))
    (P : SchemeParams) (L : ℕ) (b : Bool) (s : PaillierSlot) (hs : s.Valid P L)
    (pub priv : ModulusPlace → ℕ) (μ : PMF σ)
    (p : ℕ → ℕ → DrawComp ℕ) (q : σ → ℕ → ℕ → DrawComp ℕ)
    (hp : ∀ m, OracleComp.evalWith o (p (pub (paillierModulusPlace P s)) m) =
      μ.bind fun z => OracleComp.evalWith o (q z (pub (paillierModulusPlace P s)) m)) :
    OracleComp.evalWith o (drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s p)) =
      μ.bind fun z => OracleComp.evalWith o
        (drawPaillierBody P L b (s.index P) pub priv (paillierCipherRule P s (q z))) := by
  cases s with
  | challenge =>
    simp only [drawPaillierBody]
    have hsame z :
        ((List.range L).mapM fun i => drawBodyLayer P i (PaillierSlot.challenge.index P) pub priv
          (paillierCipherRule P .challenge (q z))) =
        ((List.range L).mapM fun i => drawBodyLayer P i (PaillierSlot.challenge.index P) pub priv
          (paillierCipherRule P .challenge p)) :=
      listMapM_congr _ fun i _ => drawBodyLayer_other P _ _ _ _ _ _ _
        (fun j h => by cases h) (fun h j he => by cases he)
    simp only [hsame]
    apply evalWith_bind_factor_left
    simpa only [paillierCipherRule, eq_self, ite_true, paillierModulusPlace] using
      hp (halfTurn (pub (.boundary 0)) b)
  | keyBit i j =>
    simp only [drawPaillierBody]
    have hsame z :=
      paillierCipherRule_other P (s := .keyBit i j) (loc := .challenge) (fun he => by cases he) (q z) p
        (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b)
    simp only [hsame]
    apply evalWith_bind_factor
    intro c
    apply evalWith_bind_factor_left
    apply evalWith_mapM_factor o _ List.nodup_range i
    · exact evalWith_layer_keyBit_factor o P i j _ pub priv μ p q hp
    · intro k _ hk z
      apply drawBodyLayer_other
      · intro j' he
        exact hk (PaillierSlot.keyBit.inj he).1
      · intro h j he
        cases he
  | monomial i h j =>
    simp only [drawPaillierBody]
    have hsame z :=
      paillierCipherRule_other P (s := .monomial i h j) (loc := .challenge) (fun he => by cases he) (q z) p
        (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b)
    simp only [hsame]
    apply evalWith_bind_factor
    intro c
    apply evalWith_bind_factor_left
    apply evalWith_mapM_factor o _ List.nodup_range i
    · exact evalWith_layer_monomial_factor o P i h j _ pub priv μ hs.2.2 p q hp
    · intro k _ hk z
      apply drawBodyLayer_other
      · intro j' he
        cases he
      · intro h' j' he
        exact hk (PaillierSlot.monomial.inj he).1

end LevelledHE.Lib.Security

end
