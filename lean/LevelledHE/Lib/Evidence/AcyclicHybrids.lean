module

public import LevelledHE.Defs.Amend.Acyclic
public import LevelledHE.Lib.Security.MaskDraw
import LevelledHE.Sanity.Amend.Acyclic

@[expose] public section

namespace LevelledHE.Lib.Evidence

open Cslib Cslib.Probability Security

/-- Draw only the public matrix and masked or replaced exponent at one field. -/
noncomputable def drawAcyclicRow (P : SchemeParams) (r : ℕ) (x : ℕ → Bool) (kept : Bool) :
    DrawComp MaskOutput :=
  (fun m => (m.1, m.2.2)) <$> drawHybridMask P r x kept

/-- Draw the public fields in order, replacing exactly the initial segment. -/
noncomputable def drawAcyclicRows (P : SchemeParams) (x : ℕ → Bool) :
    List ℕ → ℕ → DrawComp (List MaskOutput)
  | [], _ => pure []
  | r :: rs, h => do
    let v ← drawAcyclicRow P r x (decide (h = 0))
    let vs ← drawAcyclicRows P x rs (h - 1)
    pure (v :: vs)

private noncomputable def drawAcyclicUniform (P : SchemeParams) (r : ℕ) :
    DrawComp (List ℕ) :=
  (List.range (4 * P.t)).mapM fun _ => drawField P.t r

private theorem exactEval_mapM_cons {α β : Type} (f : α → DrawComp β) (a : α) (as : List α) :
    ((a :: as).mapM f).exactEval = (f a).exactEval.bind (fun v =>
      (as.mapM f).exactEval.map (List.cons v)) := by
  simp only [List.mapM_cons, exactEval_bind, exactEval_pure]
  rfl

private theorem exactEval_drawAcyclicRows_cons (P : SchemeParams) (x : ℕ → Bool)
    (r : ℕ) (rs : List ℕ) (h : ℕ) :
    (drawAcyclicRows P x (r :: rs) h).exactEval =
      (drawAcyclicRow P r x (decide (h = 0))).exactEval.bind (fun v =>
        (drawAcyclicRows P x rs (h - 1)).exactEval.map (List.cons v)) := by
  simp only [drawAcyclicRows, exactEval_bind, exactEval_pure]
  rfl

private theorem uniformRow_law (P : SchemeParams) (r : ℕ) (x : ℕ → Bool) :
    (drawAcyclicRow P r x false).exactEval =
      (drawHybridMask P r x true).exactEval.bind (fun v =>
        (drawAcyclicUniform P r).exactEval.map (fun u => (v.1, u))) := by
  simp only [drawAcyclicRow, drawHybridMask, Bool.false_eq_true, ↓reduceIte,
    exactEval_map, exactEval_bind, exactEval_pure, PMF.map_bind, PMF.pure_map, PMF.bind_bind,
    PMF.pure_bind, PMF.bind_const, drawAcyclicUniform]
  rfl

private theorem drawAcyclicRows_eq_fuse (P : SchemeParams) (x : ℕ → Bool) (rs : List ℕ) (h : ℕ) :
    (rs.mapM (fun r => drawHybridMask P r x true)).exactEval.bind (fun vs =>
      ((rs.take h).mapM (drawAcyclicUniform P)).exactEval.map (fun uniform =>
        (vs.map (·.1)).zip (uniform ++ (vs.map (·.2.2)).drop h))) =
    (drawAcyclicRows P x rs h).exactEval := by
  induction rs generalizing h with
  | nil =>
    simp only [List.mapM_nil, List.take_nil, exactEval_pure, PMF.pure_bind, PMF.pure_map,
      List.map_nil, List.zip_nil_left, drawAcyclicRows]
  | cons r rs ih =>
    rw [exactEval_drawAcyclicRows_cons, exactEval_mapM_cons]
    cases h with
    | zero =>
      simp only [List.take_zero, List.mapM_nil, exactEval_pure, PMF.pure_map, List.nil_append,
        List.drop_zero, drawAcyclicRow, exactEval_map, PMF.bind_map, PMF.bind_bind,
        Nat.zero_sub, decide_true, Function.comp_def, List.map_cons, List.zip_cons_cons]
      rw [← ih 0]
      simp only [List.take_zero, List.mapM_nil, exactEval_pure, PMF.pure_map, List.nil_append,
        List.drop_zero, PMF.map_bind, PMF.pure_map]
    | succ h =>
      simp only [List.take_succ_cons, exactEval_mapM_cons, List.map_cons, List.drop_succ_cons,
        List.cons_append, List.zip_cons_cons, Nat.succ_sub_one, Nat.succ_ne_zero, decide_false,
        uniformRow_law, PMF.bind_bind, PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.map_comp]
      rw [← ih h]
      apply congrArg (PMF.bind _)
      funext v
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
      rw [PMF.bind_comm]

/-- Each field's fixed-width block interleaves its matrix with its exponent. -/
def acyclicFieldWord (r : ℕ) (row : MaskOutput) : List Bool :=
  (row.1.flatten ++ row.2).flatMap (writeBits (Nat.clog 2 r))

/-- Concatenate the blocks in the scheme's field order. -/
def acyclicFieldsWord (rs : List ℕ) (rows : List MaskOutput) : List Bool :=
  (rs.zip rows).flatMap fun (r, row) => acyclicFieldWord r row

theorem zip_map_projections {α β : Type} (rows : List (α × β)) :
    (rows.map Prod.fst).zip (rows.map Prod.snd) = rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rcases row with ⟨a, b⟩
    simp only [List.map_cons, List.zip_cons_cons, ih]

private theorem acyclicPublicKey_eq_fields (π : TransitionParams) (N : ℕ)
    (As : List (List (List ℕ))) (ys : List (List ℕ)) :
    encAcyclicPublicKey π ⟨N, N, As, ys, []⟩ =
      writeBits (4 * π.t) N ++ acyclicFieldsWord (rList π) (As.zip ys) := by
  simp only [encAcyclicPublicKey, encClosedTransitionData, List.flatMap_nil, List.append_nil,
    acyclicFieldsWord, acyclicFieldWord]

/-- The acyclic hybrid uses the fused row law. The clean or uniform challenge is drawn
independently given the modulus. -/
theorem exactEval_drawAcyclicHybrid_eq_rows (P : SchemeParams) (N : ℕ) (b : Bool) (h : ℕ) :
    let π := P.toTransitionParams
    let fields := rList π
    (drawAcyclicHybrid P N b h).exactEval =
      (drawAcyclicRows P (fun i => (decExp N π.Q).testBit i) fields h).exactEval.bind (fun rows =>
        (if fields.length < h then drawUnit P.t N else drawCleanBit P.t N b).exactEval.map
          (fun c => writeBits (4 * P.t) N ++ acyclicFieldsWord fields rows ++ writeBits (4 * P.t) c)) := by
  dsimp only
  rw [← drawAcyclicRows_eq_fuse]
  by_cases hcut : (rList P.toTransitionParams).length < h <;>
    simp only [drawAcyclicHybrid, drawMasked, drawHybridMask, ↓reduceIte, exactEval_bind,
      exactEval_pure, PMF.bind_bind, PMF.pure_bind, PMF.bind_map, Function.comp_def,
      acyclicPublicKey_eq_fields, hcut] <;> rfl

/-- Once the cut reaches the full field list, the field draws do not use the source bits. -/
theorem drawAcyclicRows_eq_of_length_le (P : SchemeParams) (x x' : ℕ → Bool) (rs : List ℕ)
    {h : ℕ} (hh : rs.length ≤ h) :
    drawAcyclicRows P x rs h = drawAcyclicRows P x' rs rs.length := by
  induction rs generalizing h with
  | nil => simp only [drawAcyclicRows]
  | cons r rs ih =>
    have hpos : h ≠ 0 := by simpa using (show 0 < h from (List.length_pos_of_ne_nil (by simp)).trans_le hh).ne'
    have hle : rs.length ≤ h - 1 := by simp only [List.length_cons] at hh; omega
    simp only [drawAcyclicRows, hpos, decide_false, List.length_cons, Nat.succ_ne_zero,
      Nat.add_sub_cancel, ih hle, drawAcyclicRow, drawHybridMask, Bool.false_eq_true, ↓reduceIte]

/-- Split the field sequence while restricting the cut to each sublist. -/
theorem drawAcyclicRows_append (P : SchemeParams) (x : ℕ → Bool) (ls rs : List ℕ) (h : ℕ) :
    drawAcyclicRows P x (ls ++ rs) h = (do
      let left ← drawAcyclicRows P x ls h
      let right ← drawAcyclicRows P x rs (h - ls.length)
      pure (left ++ right)) := by
  induction ls generalizing h with
  | nil =>
    simp only [List.nil_append, drawAcyclicRows, List.length_nil, Nat.sub_zero, pure_bind]
    rw [bind_pure]
  | cons r ls ih =>
    simp only [List.cons_append, drawAcyclicRows, ih, List.length_cons, bind_assoc, pure_bind,
      Nat.sub_sub, Nat.add_comm 1 ls.length]

/-- The exact traversal returns one row for each field. -/
theorem drawAcyclicRows_length_of_mem (P : SchemeParams) (x : ℕ → Bool) (rs : List ℕ)
    (h : ℕ) {rows : List MaskOutput}
    (hr : rows ∈ (drawAcyclicRows P x rs h).exactEval.support) :
    rows.length = rs.length := by
  induction rs generalizing h rows with
  | nil =>
    simp only [drawAcyclicRows, exactEval_pure, PMF.mem_support_pure_iff] at hr
    subst rows
    rfl
  | cons r rs ih =>
    rw [exactEval_drawAcyclicRows_cons, PMF.mem_support_bind_iff] at hr
    obtain ⟨row, _, htail⟩ := hr
    rw [PMF.mem_support_map_iff] at htail
    obtain ⟨tail, htail, rfl⟩ := htail
    rw [List.length_cons, List.length_cons, ih _ htail]

/-- Concatenating the separately encoded fields agrees with encoding the concatenated rows. -/
theorem acyclicFieldsWord_append (ls rs : List ℕ) (left right : List MaskOutput)
    (hlen : ls.length = left.length) :
    acyclicFieldsWord (ls ++ rs) (left ++ right) =
      acyclicFieldsWord ls left ++ acyclicFieldsWord rs right := by
  simp only [acyclicFieldsWord, List.zip_append hlen, List.flatMap_append]

end LevelledHE.Lib.Evidence

end
