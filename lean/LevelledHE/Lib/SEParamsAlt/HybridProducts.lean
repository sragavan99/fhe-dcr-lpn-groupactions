module

public import LevelledHE.Lib.SESecurity.ChainLayout
public import CslibFrontier.Probability.IID
public import CslibFrontier.Probability.PMF.Pointwise
public import CslibFrontier.Foundations.Data.List.Lookup
public import CslibFrontier.Foundations.Data.List.RowMajor

@[expose] public section

namespace LevelledHE.Lib.SEParamsAlt

open SE Cslib Cslib.Probability

/-- Expose indexed list sampling as a product law on finite tuples. -/
theorem mapM_ofFn_eq_piFin {α β : Type} {n : ℕ} (xs : Fin n → α) (next : α → PMF β) :
    (List.ofFn xs).mapM next = (Probability.PMF.piFin (fun i => next (xs i))).map List.ofFn := by
  induction n with
  | zero => simp [Probability.PMF.piFin]
  | succ n ih =>
    rw [List.ofFn_succ, List.mapM_cons, ih, Probability.PMF.piFin, PMF.map_bind]
    simp only [PMF.monad_bind_eq_bind]
    congr 1
    funext a
    let tail := Probability.PMF.piFin (fun i => next (xs i.succ))
    change (tail.map List.ofFn).map (List.cons a) = (tail.map (Fin.cons a)).map List.ofFn
    rw [PMF.map_comp, PMF.map_comp]
    exact congrArg (PMF.map · tail) (funext fun rest => (List.ofFn_cons a rest).symm)

private theorem piFin_succAbove {α : Type} {n : ℕ} (p : Fin (n + 1) → PMF α) (k : Fin (n + 1)) :
    Probability.PMF.piFin p = (p k).bind fun x =>
      (Probability.PMF.piFin (fun i => p (k.succAbove i))).map (k.insertNth x) := by
  ext v
  rw [Probability.PMF.bind_map_apply_eq_of_unique (p k) (a₀ := v k) (b₀ := k.removeNth v)
      ((Fin.insertNth_eq_iff).mpr ⟨rfl, rfl⟩)
      (fun a _ rest _ he => Fin.insertNth_eq_iff.mp he),
    Probability.PMF.piFin_apply, Probability.PMF.piFin_apply, Fin.prod_univ_succAbove _ k]
  rfl

/-- Fill the missing coordinate in a tuple of length `n - 1`. -/
def fillCoordinate {α : Type} {n : ℕ} (k : Fin n) (x : α) (rest : Fin (n - 1) → α) :
    Fin n → α :=
  match n, k, rest with
  | .succ _, k, rest => k.insertNth x rest

/-- The position of a nontarget coordinate in the filled tuple. -/
def skipCoordinate {n : ℕ} (k : Fin n) (i : Fin (n - 1)) : Fin n :=
  match n, k, i with
  | .succ _, k, i => k.succAbove i

/-- Split a single coordinate out of an independent tuple. -/
theorem piFin_fillCoordinate {α : Type} {n : ℕ} (p : Fin n → PMF α) (k : Fin n) :
    Probability.PMF.piFin p = (p k).bind fun x =>
      (Probability.PMF.piFin (fun i => p (skipCoordinate k i))).map (fillCoordinate k x) := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact piFin_succAbove p k

@[simp] theorem fillCoordinate_self {α : Type} {n : ℕ} (k : Fin n) (x : α)
    (rest : Fin (n - 1) → α) : fillCoordinate k x rest k = x := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact Fin.insertNth_apply_same ..

@[simp] theorem fillCoordinate_skipCoordinate {α : Type} {n : ℕ} (k : Fin n) (x : α)
    (rest : Fin (n - 1) → α) (i : Fin (n - 1)) :
    fillCoordinate k x rest (skipCoordinate k i) = rest i := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact Fin.insertNth_apply_succAbove ..

theorem skipCoordinate_ne {n : ℕ} (k : Fin n) (i : Fin (n - 1)) : skipCoordinate k i ≠ k := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact Fin.succAbove_ne k i

theorem exists_skipCoordinate {n : ℕ} {k i : Fin n} (hne : i ≠ k) :
    ∃ j : Fin (n - 1), skipCoordinate k j = i := by
  cases n with
  | zero => exact k.elim0
  | succ n => exact Fin.exists_succAbove_eq hne

theorem skipCoordinate_val {n : ℕ} (k : Fin n) (i : Fin (n - 1)) :
    (skipCoordinate k i).val = if i.val < k.val then i.val else i.val + 1 := by
  cases n with
  | zero => exact k.elim0
  | succ n =>
    change (k.succAbove i).val = _
    unfold Fin.succAbove
    split <;> rename_i h <;> simp [Fin.lt_def] at h ⊢ <;> omega

end LevelledHE.Lib.SEParamsAlt

end
