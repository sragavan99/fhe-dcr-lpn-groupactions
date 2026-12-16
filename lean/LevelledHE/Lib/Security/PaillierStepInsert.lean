module

public import LevelledHE.Lib.Security.PaillierStepBody

/-! Reading the selected plaintext and inserting the resulting ciphertext. -/

/-! Adapted from the first version’s `Lib/SecureAlt/PaillierStepInsert.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.Security

open Cslib LevelledHE.Lib.Secure LevelledHE.Lib.SecureAlt

private theorem mapM_zipIdx_map {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (xs : List α) (i : ℕ) (f : α → ℕ → m β) (g : ℕ → β → γ) :
    (fun ys : List β => (ys.zipIdx i).map fun y => g y.2 y.1) <$>
        (xs.zipIdx i).mapM (fun x => f x.1 x.2) =
      (xs.zipIdx i).mapM (fun x => g x.2 <$> f x.1 x.2) := by
  induction xs generalizing i with
  | nil => simp only [List.zipIdx_nil, List.mapM_nil, map_pure, List.map_nil]
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.mapM_cons, map_bind, map_pure, List.map_cons, bind_map_left]
    simp only [← ih, bind_map_left]

theorem mapIdx_mapM_range {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β : Type} (n : ℕ) (f : ℕ → m α) (g : ℕ → α → β) :
    List.mapIdx g <$> (List.range n).mapM f =
      (List.range n).mapM fun i => g i <$> f i := by
  have h : ((List.range n).zipIdx.map Prod.snd) = List.range n := by
    simp only [List.zipIdx_map_snd, List.length_range, ← List.range_eq_range']
  change (fun xs : List α => xs.mapIdx g) <$> _ = _
  simp only [List.mapIdx_eq_zipIdx_map]
  rw [← h]
  simp only [List.mapM_map, Function.comp_def]
  exact mapM_zipIdx_map (List.range n) 0 (fun _ j => f j) g

theorem mapIdx_mapM_zipIdx {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} (xs : List α) (f : α × ℕ → m β) (g : ℕ → β → γ) :
    List.mapIdx g <$> xs.zipIdx.mapM f =
      xs.zipIdx.mapM fun x => g x.2 <$> f x := by
  change (fun xs : List β => xs.mapIdx g) <$> _ = _
  simp only [List.mapIdx_eq_zipIdx_map]
  exact mapM_zipIdx_map xs 0 (fun a j => f (a, j)) g

/-- Transform an element at one list index. -/
def updateAt {α : Type} (i : ℕ) (f : α → α) (xs : List α) : List α :=
  xs.mapIdx fun j a => if j = i then f a else a

theorem updateAt_apply_getD {α : Type} (i : ℕ) (f : α → α) (xs : List α) (d : α) :
    updateAt i (fun _ => f (xs.getD i d)) xs = updateAt i f xs := by
  apply List.ext_getElem
  · simp [updateAt]
  · intro j hj hk
    simp only [updateAt, List.getElem_mapIdx]
    split
    · next h =>
        subst j
        rw [List.getD_eq_getElem _ _ (by simpa only [updateAt, List.length_mapIdx] using hj)]
    · rfl

/-- The selected plaintext from a successful template whose hole stores the plaintext. -/
def readPaillierPlaintext (slot : PaillierSlot) (N : ℕ) (b : Bool) (v : View) : ℕ :=
  match v.evk with
  | .key k =>
    match slot with
    | .challenge => halfTurn N b
    | .keyBit i j => (k.keyBits.getD i []).getD j 0
    | .monomial i h j => ((k.transitions.getD i []).getD h default).monomials.getD j 0
  | _ => 0

/-- Modify the selected ciphertext of a successful view. The challenge's value is supplied
separately because its view field has already been converted to a fixed-width bit word. -/
def mapPaillierCiphertext (slot : PaillierSlot) (t challenge : ℕ) (f : ℕ → ℕ) (v : View) : View :=
  match v.evk with
  | .key k =>
    match slot with
    | .challenge => { v with challenge := writeBits (4 * t) challenge }
    | .keyBit i j =>
      { v with evk := .key { k with keyBits := updateAt i (updateAt j f) k.keyBits } }
    | .monomial i h j =>
      let changeTransition := fun tr : TransitionData => { tr with monomials := updateAt j f tr.monomials }
      { v with evk := .key { k with transitions := updateAt i (updateAt h changeTransition) k.transitions } }
  | _ => v

/-- Insert a ciphertext from the Paillier experiment, leaving the exhausted view fixed. -/
def insertPaillierCiphertext (slot : PaillierSlot) (t c : ℕ) (v : View) : View :=
  mapPaillierCiphertext slot t c (fun _ => c) v

theorem insertPaillierCiphertext_read (slot : PaillierSlot) (N t : ℕ) (b : Bool) (v : View)
    (f : ℕ → ℕ) :
    insertPaillierCiphertext slot t (f (readPaillierPlaintext slot N b v)) v =
      mapPaillierCiphertext slot t (f (halfTurn N b)) f v := by
  cases hv : v.evk with
  | empty => simp only [insertPaillierCiphertext, mapPaillierCiphertext, hv]
  | zero => simp only [insertPaillierCiphertext, mapPaillierCiphertext, hv]
  | key k =>
    cases slot with
    | challenge => simp only [insertPaillierCiphertext, mapPaillierCiphertext, readPaillierPlaintext, hv]
    | keyBit i j =>
      simp only [insertPaillierCiphertext, mapPaillierCiphertext, readPaillierPlaintext, hv]
      rw [← updateAt_apply_getD i _ k.keyBits []]
      rw [updateAt_apply_getD j f, updateAt_apply_getD i (updateAt j f)]
    | monomial i h j =>
      simp only [insertPaillierCiphertext, mapPaillierCiphertext, readPaillierPlaintext, hv]
      rw [← updateAt_apply_getD i _ k.transitions []]
      rw [← updateAt_apply_getD h _ (k.transitions.getD i []) default]
      rw [updateAt_apply_getD j f]
      rw [updateAt_apply_getD h (fun tr : TransitionData => { tr with monomials := updateAt j f tr.monomials })]
      rw [updateAt_apply_getD i]

theorem updateAt_id {α : Type} (i : ℕ) (xs : List α) : updateAt i id xs = xs := by
  apply List.ext_getElem
  · simp [updateAt]
  · intro j hj hk
    simp [updateAt]

theorem map_updateAt {α β : Type} (i : ℕ) (xs : List α)
    (p : α → β) (f : α → α) (g : β → β) (h : ∀ x, p (f x) = g (p x)) :
    (updateAt i f xs).map p = updateAt i g (xs.map p) := by
  apply List.ext_getElem
  · simp only [List.length_map, updateAt, List.length_mapIdx]
  · intro j hj hk
    simp only [List.getElem_map, updateAt, List.getElem_mapIdx]
    split
    · apply h
    · rfl

private theorem bind_congr_arg {m : Type → Type} [Monad m] [LawfulMonad m]
    {α β γ : Type} {p : m α} {q : m β} {f : α → β}
    (h : f <$> p = q) (k : β → m γ) :
    (p >>= fun a => k (f a)) = q >>= k := by
  rw [← h, bind_map_left]

private noncomputable def cipherReturning (P : SchemeParams) (s : PaillierSlot) (f : ℕ → ℕ) :
    CipherRule :=
  paillierCipherRule P s (fun _ m => pure (f m))

private theorem cipherReturning_other (P : SchemeParams) {s a : PaillierSlot} (h : a ≠ s)
    (f g : ℕ → ℕ) (N m : ℕ) :
    cipherReturning P s f a N m = cipherReturning P s g a N m := by
  simp only [cipherReturning, paillierCipherRule, ite_eq_right h]

private theorem cipherReturning_selected (P : SchemeParams) (s : PaillierSlot)
    (f : ℕ → ℕ) (N m : ℕ) : cipherReturning P s f s N m = pure (f m) := by
  simp [cipherReturning, paillierCipherRule]

private theorem keyBits_returning_other (P : SchemeParams) {s : PaillierSlot}
    (i N : ℕ) (x : ℕ → Bool) (f g : ℕ → ℕ) (h : ∀ j, PaillierSlot.keyBit i j ≠ s) :
    drawBodyKeyBits P i N x (cipherReturning P s f) =
      drawBodyKeyBits P i N x (cipherReturning P s g) :=
  listMapM_congr _ fun j _ => cipherReturning_other P (h j) f g _ _

private theorem transition_returning_other (P : SchemeParams) {s : PaillierSlot} (i h cut N N' : ℕ)
    (x : ℕ → Bool) (f g : ℕ → ℕ) (hne : ∀ j, PaillierSlot.monomial i h j ≠ s) :
    drawBodyTransition P i h cut N N' x (cipherReturning P s f) =
      drawBodyTransition P i h cut N N' x (cipherReturning P s g) := by
  unfold drawBodyTransition
  congr 1
  funext m
  unfold drawBodyMonomials
  congr 1
  exact listMapM_congr _ fun p _ => cipherReturning_other P (hne p.2) f g _ _

private theorem layer_returning_other (P : SchemeParams) {s : PaillierSlot}
    (i cut : ℕ) (pub priv : ModulusPlace → ℕ) (f g : ℕ → ℕ)
    (hb : ∀ j, PaillierSlot.keyBit i j ≠ s) (hm : ∀ h j, PaillierSlot.monomial i h j ≠ s) :
    drawBodyLayer P i cut pub priv (cipherReturning P s f) =
      drawBodyLayer P i cut pub priv (cipherReturning P s g) := by
  simp only [drawBodyLayer]
  rw [keyBits_returning_other P _ _ _ _ _ hb]
  congr 1
  funext bs
  congr 1
  exact listMapM_congr _ fun h _ => transition_returning_other P _ _ _ _ _ _ _ _ (hm h)

private theorem updateAt_keyBits_returning (P : SchemeParams) (i j N : ℕ) (x : ℕ → Bool)
    (f : ℕ → ℕ) :
    updateAt j f <$> drawBodyKeyBits P i N x (cipherReturning P (.keyBit i j) id) =
      drawBodyKeyBits P i N x (cipherReturning P (.keyBit i j) f) := by
  unfold updateAt drawBodyKeyBits
  rw [mapIdx_mapM_range]
  refine listMapM_congr _ fun k _ => ?_
  by_cases h : k = j
  · subst k
    simp only [eq_self, ite_true, cipherReturning_selected, map_pure, id_eq]
  · rw [cipherReturning_other P (f := f) (g := id) (fun he => h (PaillierSlot.keyBit.inj he).2)]
    simp only [ite_eq_right h, id_map']

private theorem updateAt_monomials_returning (P : SchemeParams) (i h j N : ℕ) (m : List (List ℕ))
    (f : ℕ → ℕ) :
    updateAt j f <$> drawBodyMonomials P i h N m (cipherReturning P (.monomial i h j) id) =
      drawBodyMonomials P i h N m (cipherReturning P (.monomial i h j) f) := by
  unfold updateAt drawBodyMonomials
  rw [mapIdx_mapM_zipIdx]
  refine listMapM_congr _ fun p _ => ?_
  rcases p with ⟨M, k⟩
  by_cases hj : k = j
  · subst k
    simp only [eq_self, ite_true, cipherReturning_selected, map_pure, id_eq]
  · rw [cipherReturning_other P (f := f) (g := id) (fun he => hj (PaillierSlot.monomial.inj he).2.2)]
    simp only [ite_eq_right hj, id_map']

private def mapMonomialsAt (j : ℕ) (f : ℕ → ℕ) (tr : TransitionData) : TransitionData :=
  { tr with monomials := updateAt j f tr.monomials }

private theorem updateAt_transition_returning (P : SchemeParams) (i h j cut N N' : ℕ)
    (x : ℕ → Bool) (f : ℕ → ℕ) :
    mapMonomialsAt j f <$> drawBodyTransition P i h cut N N' x (cipherReturning P (.monomial i h j) id) =
      drawBodyTransition P i h cut N N' x (cipherReturning P (.monomial i h j) f) := by
  simp only [drawBodyTransition, map_bind, map_pure, mapMonomialsAt]
  congr 1
  funext m
  exact bind_congr_arg (updateAt_monomials_returning P i h j N' m.2.1 f)
    (fun mons => pure (⟨N, N', m.1, m.2.2, mons⟩ : TransitionData))

private theorem updateAt_keyLayer_returning (P : SchemeParams) (i j cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (f : ℕ → ℕ) :
    (fun a => (updateAt j f a.1, a.2)) <$>
        drawBodyLayer P i cut pub priv (cipherReturning P (.keyBit i j) id) =
      drawBodyLayer P i cut pub priv (cipherReturning P (.keyBit i j) f) := by
  simp only [drawBodyLayer, map_bind, map_pure]
  have h :
      ((List.range P.Gamma).mapM fun h => drawBodyTransition P i h cut
        (pub (transitionModulusPlace P i h)) (pub (transitionModulusPlace P i (h + 1)))
        (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j)
        (cipherReturning P (.keyBit i j) f)) =
      ((List.range P.Gamma).mapM fun h => drawBodyTransition P i h cut
        (pub (transitionModulusPlace P i h)) (pub (transitionModulusPlace P i (h + 1)))
        (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j)
        (cipherReturning P (.keyBit i j) id)) := by
    refine listMapM_congr _ fun h _ => ?_
    apply transition_returning_other
    intro j he
    cases he
  rw [h]
  exact bind_congr_arg (updateAt_keyBits_returning P i j _ _ f) (fun bs => do
    let ks ← (List.range P.Gamma).mapM fun h => drawBodyTransition P i h cut
      (pub (transitionModulusPlace P i h)) (pub (transitionModulusPlace P i (h + 1)))
      (fun j => (decExp (priv (.inner i h)) P.toTransitionParams.Q).testBit j)
      (cipherReturning P (.keyBit i j) id)
    pure (bs, ks))

private theorem updateAt_monoLayer_returning (P : SchemeParams) (i h j cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (f : ℕ → ℕ) :
    (fun a => (a.1, updateAt h (mapMonomialsAt j f) a.2)) <$>
        drawBodyLayer P i cut pub priv (cipherReturning P (.monomial i h j) id) =
      drawBodyLayer P i cut pub priv (cipherReturning P (.monomial i h j) f) := by
  simp only [drawBodyLayer, map_bind, map_pure]
  rw [keyBits_returning_other P (f := f) (g := id) _ _ _ (fun k he => by cases he)]
  congr 1
  funext bs
  refine bind_congr_arg (f := updateAt h (mapMonomialsAt j f)) ?_ (fun ks => pure (bs, ks))
  unfold updateAt
  rw [mapIdx_mapM_range]
  refine listMapM_congr _ fun h' _ => ?_
  by_cases hh : h' = h
  · subst h'
    simp only [eq_self, ite_true]
    exact updateAt_transition_returning P i h j cut _ _ _ f
  · rw [transition_returning_other P (f := f) (g := id) _ _ _ _ _ _
      (fun j' he => hh (PaillierSlot.monomial.inj he).2.1)]
    simp only [ite_eq_right hh, id_map']

private theorem updateAt_keyLayers_returning (P : SchemeParams) (L i j cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (f : ℕ → ℕ) :
    updateAt i (fun a => (updateAt j f a.1, a.2)) <$>
        (List.range L).mapM (fun k => drawBodyLayer P k cut pub priv (cipherReturning P (.keyBit i j) id)) =
      (List.range L).mapM (fun k => drawBodyLayer P k cut pub priv (cipherReturning P (.keyBit i j) f)) := by
  unfold updateAt
  rw [mapIdx_mapM_range]
  refine listMapM_congr _ fun k _ => ?_
  by_cases hi : k = i
  · subst k
    simp only [eq_self, ite_true]
    exact updateAt_keyLayer_returning P i j cut pub priv f
  · rw [layer_returning_other P (f := f) (g := id) _ _ _ _
      (fun k' he => hi (PaillierSlot.keyBit.inj he).1) (fun _ _ he => by cases he)]
    simp only [ite_eq_right hi, id_map']

private theorem updateAt_monoLayers_returning (P : SchemeParams) (L i h j cut : ℕ)
    (pub priv : ModulusPlace → ℕ) (f : ℕ → ℕ) :
    updateAt i (fun a => (a.1, updateAt h (mapMonomialsAt j f) a.2)) <$>
        (List.range L).mapM (fun k => drawBodyLayer P k cut pub priv (cipherReturning P (.monomial i h j) id)) =
      (List.range L).mapM (fun k => drawBodyLayer P k cut pub priv (cipherReturning P (.monomial i h j) f)) := by
  unfold updateAt
  rw [mapIdx_mapM_range]
  refine listMapM_congr _ fun k _ => ?_
  by_cases hi : k = i
  · subst k
    simp only [eq_self, ite_true]
    exact updateAt_monoLayer_returning P i h j cut pub priv f
  · rw [layer_returning_other P (f := f) (g := id) _ _ _ _
      (fun _ he => by cases he) (fun _ _ he => hi (PaillierSlot.monomial.inj he).1)]
    simp only [ite_eq_right hi, id_map']

private def bodyView (P : SchemeParams) (L : ℕ) (pub : ModulusPlace → ℕ) (c : ℕ)
    (layers : List (List ℕ × List TransitionData)) : View :=
  { pk := .modulus (pub (.boundary 0))
    evk := .key
      { boundary := (List.range (L + 1)).map fun i => pub (.boundary i)
        inner := (List.range L).map fun i => (List.range P.Gamma).map fun h =>
          pub (transitionModulusPlace P i h)
        keyBits := layers.map Prod.fst
        transitions := layers.map Prod.snd }
    challenge := writeBits (4 * P.t) c }

/-- Interpreting the saved plaintext at the selected slot is the same as applying that
interpretation in the ciphertext rule itself. -/
theorem drawPaillierBody_map_cipherReturning (P : SchemeParams) (L : ℕ) (b : Bool)
    (cut : ℕ) (s : PaillierSlot) (pub priv : ModulusPlace → ℕ) (f : ℕ → ℕ) :
    mapPaillierCiphertext s P.t (f (halfTurn (pub (.boundary 0)) b)) f <$>
        drawPaillierBody P L b cut pub priv (paillierCipherRule P s (fun _ m => pure m)) =
      drawPaillierBody P L b cut pub priv (paillierCipherRule P s (fun _ m => pure (f m))) := by
  change _ <$> drawPaillierBody P L b cut pub priv (cipherReturning P s id) =
    drawPaillierBody P L b cut pub priv (cipherReturning P s f)
  cases s with
  | challenge =>
    simp only [drawPaillierBody, map_bind, map_pure, cipherReturning_selected, pure_bind,
      mapPaillierCiphertext]
    congr 1
  | keyBit i j =>
    simp only [drawPaillierBody, map_bind, map_pure,
      cipherReturning_other P (s := .keyBit i j) (a := .challenge) (fun he => by cases he) f id]
    apply congrArg (Bind.bind (ordinaryCipherRule P ((PaillierSlot.keyBit i j).index P)
      .challenge (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b)))
    funext c
    have hp1 (xs : List (List ℕ × List TransitionData)) :=
      map_updateAt i xs Prod.fst (fun a => (updateAt j f a.1, a.2)) (updateAt j f) (fun _ => rfl)
    have hp2 (xs : List (List ℕ × List TransitionData)) :=
      map_updateAt i xs Prod.snd (fun a => (updateAt j f a.1, a.2)) id (fun _ => rfl)
    let g := fun a : List ℕ × List TransitionData => (updateAt j f a.1, a.2)
    have hView (xs : List (List ℕ × List TransitionData)) :
        mapPaillierCiphertext (.keyBit i j) P.t (f (halfTurn (pub (.boundary 0)) b)) f
          (bodyView P L pub c xs) = bodyView P L pub c (updateAt i g xs) := by
      simp only [mapPaillierCiphertext, bodyView, g, hp1, hp2, updateAt_id]
    change (do
      let layers ← (List.range L).mapM fun k => drawBodyLayer P k cut pub priv
        (cipherReturning P (.keyBit i j) id)
      pure (mapPaillierCiphertext (.keyBit i j) P.t (f (halfTurn (pub (.boundary 0)) b)) f
        (bodyView P L pub c layers))) = _
    simp only [hView]
    exact bind_congr_arg (updateAt_keyLayers_returning P L i j cut pub priv f)
      (fun layers => pure (bodyView P L pub c layers))
  | monomial i h j =>
    simp only [drawPaillierBody, map_bind, map_pure,
      cipherReturning_other P (s := .monomial i h j) (a := .challenge) (fun he => by cases he) f id]
    apply congrArg (Bind.bind (ordinaryCipherRule P ((PaillierSlot.monomial i h j).index P)
      .challenge (pub (.boundary 0)) (halfTurn (pub (.boundary 0)) b)))
    funext c
    let g := fun a : List ℕ × List TransitionData => (a.1, updateAt h (mapMonomialsAt j f) a.2)
    have hp1 (xs : List (List ℕ × List TransitionData)) :=
      map_updateAt i xs Prod.fst g id (fun _ => rfl)
    have hp2 (xs : List (List ℕ × List TransitionData)) :=
      map_updateAt i xs Prod.snd g (updateAt h (mapMonomialsAt j f)) (fun _ => rfl)
    have hView (xs : List (List ℕ × List TransitionData)) :
        mapPaillierCiphertext (.monomial i h j) P.t (f (halfTurn (pub (.boundary 0)) b)) f
          (bodyView P L pub c xs) = bodyView P L pub c (updateAt i g xs) := by
      simp only [mapPaillierCiphertext, bodyView, hp1, hp2, updateAt_id]
      rfl
    change (do
      let layers ← (List.range L).mapM fun k => drawBodyLayer P k cut pub priv
        (cipherReturning P (.monomial i h j) id)
      pure (mapPaillierCiphertext (.monomial i h j) P.t (f (halfTurn (pub (.boundary 0)) b)) f
        (bodyView P L pub c layers))) = _
    simp only [hView]
    exact bind_congr_arg (updateAt_monoLayers_returning P L i h j cut pub priv f)
      (fun layers => pure (bodyView P L pub c layers))

end LevelledHE.Lib.Security

end
