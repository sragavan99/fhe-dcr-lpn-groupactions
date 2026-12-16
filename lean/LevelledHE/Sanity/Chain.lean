module

public import LevelledHE.Defs.Chain
import LevelledHE.Sanity.Assumptions
import LevelledHE.Sanity.Samplers

/-!
# Sanity checks for `Defs/Chain.lean`

Paper: section "Security", `lem:chain`. The clear branch of `chainView` is checked in
`Sanity/Levelled.lean` (both views are the fixed view `(empty, empty, [b])`). The ordinary branch
needs astronomically large `λ`, so it is checked here at the level of supports, for every `λ` at
which the setup tests pass, with **any** answers to the sampler requests
(`OracleComp.supportWith`, which contains the support of the scheme's capped run and of the exact
run):

- **The dummy branch** (gate 1b pre-pass, group 4, finding G4-5): when the first prime request is
  exhausted (answered `none`), `view` and `chainView` both give the dummy view
  `(M_0 = 0, evk = 0, 4t zero bits)`, under every law of the other answers (`view_chainView_dummy`);
  likewise when the first request succeeds and the second one, which avoids the first prime, is
  exhausted (`view_chainView_dummy_second`; gate 1b external audit, group 4, finding 3). Both use a
  law of the answers that depends on the request only, so every slot fails the same way; the case
  of one failed slot among successful ones is not checked (a scripted run with state through
  KeyGen's `do` block costs the kernel about 15–20 s per theorem, and this file already has one slow
  theorem). Negative control: an Enc without the dummy-key test would encrypt under `M_0 = 0` and
  output the word of `1`, not `4t` zeros (`encNoDummy_dummy`).
- **The challenge has `4t` bits** on the ordinary branch, dummy keys included, in both views
  (`chainView_challenge_length`, `view_challenge_length`), also for the laws of the capped and of
  the exact run; negative control: on the clear branch it has one bit
  (`chainView_clear_challenge`).
- **The evaluation key has its shapes and the transition keys form the chain of moduli**
  (`chainView_transitionsChained`): in every output of `chainView` with an evaluation key, there are
  `L + 1` boundary moduli, `L` layers of `Γ` inner moduli, of `4t` encrypted key bits and of `Γ`
  transition keys, the public key is the first boundary modulus `M_0`, and the transition key
  `(ι, h)` leaves `N_{ι,h}` (the `h`-th inner modulus of layer `ι`) and enters `N_{ι,h+1}`, with
  `N_{ι,Γ} = M_{ι+1}` (the next boundary modulus). The chain alone compares defaults: the empty key
  satisfies it (`transitionsChained_empty`; gate 1b external audit, group 4, finding 4), and so does a
  key with one layer of two transition keys `0 → 0` and no moduli tables, which also has the numbers
  of transition keys that the earlier shape check counted (`transitionsChained_noTables`; gate 1
  delta external audit, group 2, finding F5 and instantiation 5); the dimensions of the moduli tables
  exclude both, and make every lookup of the chain in range. Negative controls: the predicate fails
  on a toy key whose transitions stay at their modulus (`N' = N_{ι,h}`, an off-by-one), with the
  public key `M_L` in place of `M_0`, and without the key bits (`transitionsChained_wrongPk`). The
  conclusion is conditional on an evaluation key. With arbitrary answers it permits moduli
  of zero (for example from an answer of `some 0` to a prime request).
- **The plaintext sources** (`chainView_first_plaintexts`): with one layer, project the first key
  bits and masked exponents together with the current boundary and inner moduli. The key bits
  use `D_{M_0}` and the masked values use `D^{(Q)}_{N_{0,0}}`. Using `M_1` or `N_{0,1}` instead
  changes the checked association between moduli and payloads.
- **A supported ordinary key** (`chainView_supported_key`): when setup passes and a balanced
  pair of the requested prime length is available, the capped law can draw it at every modulus
  position and produce a key. An always-dummy variant has no such outcome.
-/

@[expose] public section

namespace LevelledHE.Sanity.Chain

open Cslib Cslib.Crypto Cslib.Probability LevelledHE

/-! ### Programs evaluated with fixed answers, and their supports -/

/-- A program mapped over a list, every call of which evaluates to a point mass, evaluates to the
point mass at the mapped list. -/
theorem evalWith_mapM_pure {α β : Type} (o : SamplerRequest → PMF (Option ℕ)) (f : α → DrawComp β)
    (g : α → β) (l : List α) (h : ∀ a ∈ l, OracleComp.evalWith o (f a) = PMF.pure (g a)) :
    OracleComp.evalWith o (l.mapM f) = PMF.pure (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, OracleComp.evalWith_bind, h a List.mem_cons_self, PMF.pure_bind,
      OracleComp.evalWith_bind, ih fun a ha => h a (List.mem_cons_of_mem _ ha), PMF.pure_bind]
    rfl

/-- The possible results of a program mapped over a list: a list of the same length, each entry a
possible result of the program at the matching element. -/
theorem forall₂_of_mem_supportWith_mapM {α β : Type} {possible : (q : SamplerRequest) → Set (Option ℕ)}
    (f : α → DrawComp β) (l : List α) (r : List β)
    (h : r ∈ OracleComp.supportWith possible (l.mapM f)) :
    List.Forall₂ (fun a b => b ∈ OracleComp.supportWith possible (f a)) l r := by
  induction l generalizing r with
  | nil =>
    have : r = [] := h
    subst this
    exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.mapM_cons, OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨b, hb, h⟩ := h
    rw [OracleComp.mem_supportWith_bind_iff] at h
    obtain ⟨bs, hbs, h⟩ := h
    have : r = b :: bs := h
    subst this
    exact List.Forall₂.cons hb (ih bs hbs)

/-- Every result of the scheme's run (capped draws) is a possible result with any answers. -/
theorem mem_supportWith_of_run {α : Type} {P : DrawComp α} {a : α}
    (h : a ∈ (ProbComp.eval (DrawComp.run P)).support) :
    a ∈ OracleComp.supportWith (fun _ => Set.univ) P := by
  have he : ProbComp.eval (DrawComp.run P) =
      OracleComp.evalWith (fun q => ProbComp.eval (SamplerRequest.sampler q).run) P := by
    rw [DrawComp.run, cappedRun, ProbComp.eval_interpret, OracleComp.evalWith_eq_interpret]
  rw [he, OracleComp.support_evalWith] at h
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) P h

/-- Every result of the run with exact draws is a possible result with any answers. -/
theorem mem_supportWith_of_exactEval {α : Type} {P : DrawComp α} {a : α}
    (h : a ∈ (DrawComp.exactEval P).support) :
    a ∈ OracleComp.supportWith (fun _ => Set.univ) P := by
  rw [DrawComp.exactEval, exactRun, OracleComp.support_evalWith] at h
  exact OracleComp.supportWith_mono (fun _ => Set.subset_univ _) P h

/-! ### The dummy branch -/

/-- **The dummy view** at prime length `t`: `pk = M_0 = 0`, `evk = 0`, and the `4t` zero bits that
Enc outputs with a dummy key. -/
def dummyView (t : ℕ) : View := ⟨.modulus 0, .zero, List.replicate (4 * t) false⟩

/-- A modulus whose first prime request is exhausted is `none`. -/
theorem evalWith_drawModulus (o : SamplerRequest → PMF (Option ℕ)) (t v : ℕ)
    (ho : o (.prime t v none) = PMF.pure none) :
    OracleComp.evalWith o (drawModulus t v) = PMF.pure none := by
  simp only [drawModulus, drawPrime, OracleComp.evalWith_bind, OracleComp.evalWith_query, ho,
    PMF.pure_bind]
  rfl

/-- **On the dummy branch both views are the dummy view** (gate 1b pre-pass, group 4, G4-5): if the
setup tests pass and the first prime request is exhausted (answered `none`), then, whatever the laws
of the other requests, `view` and `chainView` are the point mass at `dummyView t`. The law `o` is a
function of the request, so every slot's first request is exhausted here: this does not check a
single failed slot among successful ones (gate 1b external audit, group 4, finding 3). -/
theorem view_chainView_dummy (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam)
    (o : SamplerRequest → PMF (Option ℕ))
    (ho : o (.prime (S.prm lam).t (logLam lam) none) = PMF.pure none) :
    OracleComp.evalWith o (S.view lam L b) = PMF.pure (dummyView (S.prm lam).t) ∧
      OracleComp.evalWith o (S.chainView lam L b) = PMF.pure (dummyView (S.prm lam).t) := by
  have hbnd := evalWith_mapM_pure o (fun _ => drawModulus (S.prm lam).t (logLam lam))
    (fun _ => none) (List.range (L + 1)) fun _ _ => evalWith_drawModulus o _ _ ho
  have hinn := evalWith_mapM_pure o
    (fun _ => (List.range (S.prm lam).Gamma).mapM fun _ => drawModulus (S.prm lam).t (logLam lam))
    (fun _ => (List.range (S.prm lam).Gamma).map fun _ => none) (List.range L) fun _ _ =>
      evalWith_mapM_pure o _ _ _ fun _ _ => evalWith_drawModulus o _ _ ho
  have hnone : ((List.range (L + 1)).map fun _ => (none : Option (ℕ × ℕ))).mapM id = none := by
    rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons]
    rfl
  constructor
  · simp only [LevelledSetup.view, LevelledSetup.keyGen, ite_eq_left hT, OracleComp.evalWith_bind, hbnd,
      PMF.pure_bind, hinn, hnone]
    simp [LevelledSetup.enc, hT, dummyView, Keys.dummy]
  · simp only [LevelledSetup.chainView, ite_eq_left hT, OracleComp.evalWith_bind, hbnd, PMF.pure_bind,
      hinn, hnone]
    rfl

/-- A modulus whose first prime request returns `p` and whose second request (avoiding `p`) is
exhausted is `none`. -/
theorem evalWith_drawModulus_second (o : SamplerRequest → PMF (Option ℕ)) (t v p : ℕ)
    (ho₁ : o (.prime t v none) = PMF.pure (some p))
    (ho₂ : o (.prime t v (some p)) = PMF.pure none) :
    OracleComp.evalWith o (drawModulus t v) = PMF.pure none := by
  simp only [drawModulus, drawPrime, OracleComp.evalWith_bind, OracleComp.evalWith_query, ho₁,
    PMF.pure_bind, ho₂]
  rfl

/-- **A second-prime failure after a success also gives the dummy view** (gate 1b external audit,
group 4, finding 3): if the setup tests pass, the first prime request returns `p` and the second one
(which avoids `p`) is exhausted, then `view` and `chainView` are the point mass at `dummyView t`. -/
theorem view_chainView_dummy_second (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam)
    (o : SamplerRequest → PMF (Option ℕ)) (p : ℕ)
    (ho₁ : o (.prime (S.prm lam).t (logLam lam) none) = PMF.pure (some p))
    (ho₂ : o (.prime (S.prm lam).t (logLam lam) (some p)) = PMF.pure none) :
    OracleComp.evalWith o (S.view lam L b) = PMF.pure (dummyView (S.prm lam).t) ∧
      OracleComp.evalWith o (S.chainView lam L b) = PMF.pure (dummyView (S.prm lam).t) := by
  have hbnd := evalWith_mapM_pure o (fun _ => drawModulus (S.prm lam).t (logLam lam))
    (fun _ => none) (List.range (L + 1)) fun _ _ => evalWith_drawModulus_second o _ _ _ ho₁ ho₂
  have hinn := evalWith_mapM_pure o
    (fun _ => (List.range (S.prm lam).Gamma).mapM fun _ => drawModulus (S.prm lam).t (logLam lam))
    (fun _ => (List.range (S.prm lam).Gamma).map fun _ => none) (List.range L) fun _ _ =>
      evalWith_mapM_pure o _ _ _ fun _ _ => evalWith_drawModulus_second o _ _ _ ho₁ ho₂
  have hnone : ((List.range (L + 1)).map fun _ => (none : Option (ℕ × ℕ))).mapM id = none := by
    rw [List.range_succ_eq_map, List.map_cons, List.mapM_cons]
    rfl
  constructor
  · simp only [LevelledSetup.view, LevelledSetup.keyGen, ite_eq_left hT, OracleComp.evalWith_bind,
      hbnd, PMF.pure_bind, hinn, hnone]
    simp [LevelledSetup.enc, hT, dummyView, Keys.dummy]
  · simp only [LevelledSetup.chainView, ite_eq_left hT, OracleComp.evalWith_bind, hbnd,
      PMF.pure_bind, hinn, hnone]
    rfl

/-- The two views agree on the dummy branch. -/
theorem view_eq_chainView_dummy (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam)
    (o : SamplerRequest → PMF (Option ℕ))
    (ho : o (.prime (S.prm lam).t (logLam lam) none) = PMF.pure none) :
    OracleComp.evalWith o (S.view lam L b) = OracleComp.evalWith o (S.chainView lam L b) :=
  (view_chainView_dummy S lam L b hT o ho).1.trans (view_chainView_dummy S lam L b hT o ho).2.symm

open Classical in
/-- A plausible wrong Enc: without the dummy-key test, it encrypts under `M_0` even when `M_0 = 0`. -/
noncomputable def encNoDummy (S : LevelledSetup) (lam : ℕ) (pk : PublicKey) (b : Bool) :
    DrawComp (List Bool) :=
  if S.Tests lam then
    match pk with
    | .modulus M => writeBits (4 * (S.prm lam).t) <$> drawCleanBit (S.prm lam).t M b
    | .empty => pure (List.replicate (4 * (S.prm lam).t) false)
  else pure [b]

/-- Negative control: with the dummy public key `M_0 = 0`, the scheme's Enc outputs the `4t` zero
bits of the dummy view, while the variant outputs the word of `[Enc_0(·)] = 1` (with any answers to
its unit request), so the two views would not agree on the dummy branch. -/
theorem encNoDummy_dummy (S : LevelledSetup) (lam : ℕ) (b : Bool) (hT : S.Tests lam)
    (o : SamplerRequest → PMF (Option ℕ)) :
    OracleComp.evalWith o (S.enc lam (.modulus 0) b) =
        PMF.pure (List.replicate (4 * (S.prm lam).t) false) ∧
      OracleComp.evalWith o (encNoDummy S lam (.modulus 0) b) =
        PMF.pure (writeBits (4 * (S.prm lam).t) 1) ∧
      writeBits (4 * (S.prm lam).t) 1 ≠ List.replicate (4 * (S.prm lam).t) false := by
  have ht : 64 ≤ (S.prm lam).t := hT.t_ge
  refine ⟨by simp [LevelledSetup.enc, hT], ?_, ?_⟩
  · have h1 : ∀ μ : ℤ, ∀ ρ : ZMod (0 ^ 2), (encrypt 0 μ ρ).val = 1 := fun μ ρ => by
      simp [encrypt]
    simp only [encNoDummy, ite_eq_left hT, OracleComp.evalWith_map, drawCleanBit, drawEncrypt,
      OracleComp.evalWith_bind, OracleComp.evalWith_pure, h1]
    simp [PMF.bind_const, PMF.pure_map]
  · intro h
    have := congrArg (fun l => l.headI) h
    obtain ⟨k, hk⟩ : ∃ k, 4 * (S.prm lam).t = k + 1 := ⟨4 * (S.prm lam).t - 1, by omega⟩
    simp [writeBits, hk, List.ofFn_succ, List.replicate_succ] at this

/-! ### The challenge has `4t` bits -/

/-- **Every output of `chainView` has a challenge of `4t` bits** when the setup tests pass (the dummy
branch included), with any answers to the requests. It would catch a chain view that wrote the
challenge with another width than Enc (`writeBits (4t)`), or that gave the dummy branch the
one-bit challenge of the clear branch. -/
theorem chainView_challenge_length (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam) :
    ∀ v ∈ OracleComp.supportWith (fun _ => Set.univ) (S.chainView lam L b),
      v.challenge.length = 4 * (S.prm lam).t := by
  intro v hv
  simp only [LevelledSetup.chainView, ite_eq_left hT, OracleComp.mem_supportWith_bind_iff] at hv
  obtain ⟨bnd, -, inn, -, hv⟩ := hv
  split at hv
  · simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hv
    obtain ⟨c, -, layers, -, rfl⟩ := hv
    simp [writeBits]
  · have : v = _ := hv
    subst this
    simp

/-- **Every output of `view` has a challenge of `4t` bits** when the setup tests pass (Enc writes
`4t` bits, and `4t` zeros with a dummy key), with any answers to the requests. -/
theorem view_challenge_length (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam) :
    ∀ v ∈ OracleComp.supportWith (fun _ => Set.univ) (S.view lam L b),
      v.challenge.length = 4 * (S.prm lam).t := by
  intro v hv
  simp only [LevelledSetup.view, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hv
  obtain ⟨keys, -, c, hc, rfl⟩ := hv
  simp only [LevelledSetup.enc, ite_eq_left hT] at hc
  split at hc
  · split at hc
    · have : c = _ := hc
      subst this
      simp
    · rw [OracleComp.mem_supportWith_map_iff] at hc
      obtain ⟨x, -, rfl⟩ := hc
      simp [writeBits]
  · have : c = _ := hc
    subst this
    simp

/-- The same for the laws of the run (capped draws) and of the exact run. -/
theorem chainView_challenge_length_laws (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (hT : S.Tests lam) (v : View) :
    (v ∈ (ProbComp.eval (DrawComp.run (S.chainView lam L b))).support →
        v.challenge.length = 4 * (S.prm lam).t) ∧
      (v ∈ (DrawComp.exactEval (S.chainView lam L b)).support →
        v.challenge.length = 4 * (S.prm lam).t) :=
  ⟨fun h => chainView_challenge_length S lam L b hT v (mem_supportWith_of_run h),
    fun h => chainView_challenge_length S lam L b hT v (mem_supportWith_of_exactEval h)⟩

/-- Negative control: on the clear branch the challenge of `chainView` has one bit, never `4t`
(so the two checks above do depend on the setup tests). -/
theorem chainView_clear_challenge (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : ¬ S.Tests lam) :
    ∀ v ∈ OracleComp.supportWith (fun _ => Set.univ) (S.chainView lam L b),
      v.challenge.length = 1 ∧ v.challenge.length ≠ 4 * (S.prm lam).t := by
  intro v hv
  simp only [LevelledSetup.chainView, hT, ↓reduceIte, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at hv
  subst hv
  simp only [List.length_singleton, true_and]
  omega

/-! ### The transition keys form the chain of moduli -/

/-- `N_{ι,h}` read from an evaluation key: the `h`-th inner modulus of layer `ι` for `h < Γ`, and the
boundary modulus `M_{ι+1}` for `h ≥ Γ`. -/
def chainModulus (Γ : ℕ) (ek : EvalKey) (ι h : ℕ) : ℕ :=
  if h < Γ then (ek.inner.getD ι []).getD h 0 else ek.boundary.getD (ι + 1) 0

/-- **The transition keys of `ek` form the chain** `N_{ι,0} → N_{ι,1} → ⋯ → N_{ι,Γ} = M_{ι+1}`: for
every layer `ι < L` and `h < Γ`, the transition key `(ι, h)` leaves `N_{ι,h}` and enters
`N_{ι,h+1}`. -/
def TransitionsChained (Γ L : ℕ) (ek : EvalKey) : Prop :=
  ∀ ι < L, ∀ h < Γ,
    ((ek.transitions.getD ι []).getD h default).N = chainModulus Γ ek ι h ∧
      ((ek.transitions.getD ι []).getD h default).N' = chainModulus Γ ek ι (h + 1)

/-- **`TransitionsChained` with the shapes and the public modulus**, for prime length `t`, `Γ` inner
moduli per layer and `L` layers, of the public key `pk` and the evaluation key `ek`:
- the moduli tables have their dimensions: `L + 1` boundary moduli `M_0, …, M_L`, and `L` layers of
  `Γ` inner moduli `N_{ι,0}, …, N_{ι,Γ-1}`;
- the encrypted key bits have their dimensions: `L` layers of `4t` ciphertexts;
- the transition keys have their dimensions: `L` layers of `Γ` keys;
- the public key is the first boundary modulus, `pk = M_0`;
- the transition keys form the chain of moduli (`TransitionsChained`).
With the dimensions every lookup of `chainModulus` and of the chain is in range, so no comparison
reads a default. (The chain alone compares defaults: the empty key `⟨[], [], [], []⟩` satisfies it,
`transitionsChained_empty`; so does a key with one layer of two transition keys `0 → 0` and no
moduli tables, `transitionsChained_noTables`, gate 1 delta external audit, group 2, finding F5 and
instantiation 5, which only the dimensions of the tables exclude.) Not checked: that the moduli
are nonzero (with arbitrary answers to the prime requests, answers `some 0` give zero moduli in
tables of the right dimensions). -/
def TransitionsChainedShaped (t Γ L : ℕ) (pk : PublicKey) (ek : EvalKey) : Prop :=
  ek.boundary.length = L + 1 ∧
    ek.inner.length = L ∧ (∀ ι < L, (ek.inner.getD ι []).length = Γ) ∧
    ek.keyBits.length = L ∧ (∀ ι < L, (ek.keyBits.getD ι []).length = 4 * t) ∧
    ek.transitions.length = L ∧ (∀ ι < L, (ek.transitions.getD ι []).length = Γ) ∧
    pk = .modulus (ek.boundary.getD 0 0) ∧
    TransitionsChained Γ L ek

/-- The entries of two related lists, by index. -/
theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) (i : ℕ) (h₁ : i < l.length) (h₂ : i < r.length) : R l[i] r[i] := by
  have := h.get h₁ h₂
  simpa using this

/-- The second component of a possible result of `do let a ← A; let b ← B; pure (a, b)` is a
possible result of `B`. -/
theorem snd_mem_supportWith_pair {α β : Type} {possible : (q : SamplerRequest) → Set (Option ℕ)}
    {A : DrawComp α} {B : DrawComp β} {x : α × β}
    (h : x ∈ OracleComp.supportWith possible (A >>= fun a => B >>= fun b => pure (a, b))) :
    x.2 ∈ OracleComp.supportWith possible B := by
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨a, -, b, hb, rfl⟩ := h
  exact hb

/-- The first component of a possible result of `do let a ← A; let b ← B; pure (a, b)` is a
possible result of `A`. -/
theorem fst_mem_supportWith_pair {α β : Type} {possible : (q : SamplerRequest) → Set (Option ℕ)}
    {A : DrawComp α} {B : DrawComp β} {x : α × β}
    (h : x ∈ OracleComp.supportWith possible (A >>= fun a => B >>= fun b => pure (a, b))) :
    x.1 ∈ OracleComp.supportWith possible A := by
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨a, ha, b, -, rfl⟩ := h
  exact ha

/-- Every possible result of `drawKeyBits t N x` (with any answers) is a list of `4t` ciphertexts. -/
theorem length_of_mem_supportWith_drawKeyBits {t N : ℕ} {x : ℕ → Bool} {l : List ℕ}
    (h : l ∈ OracleComp.supportWith (fun _ => Set.univ) (drawKeyBits t N x)) :
    l.length = 4 * t := by
  have := (forall₂_of_mem_supportWith_mapM _ _ _ h).length_eq
  simpa using this.symm

/-- A possible result of `do let m ← A; let c ← B m; pure (mk m c)` is `mk m c` for some `m`, `c`. -/
theorem exists_of_mem_supportWith_mk {α β γ : Type}
    {possible : (q : SamplerRequest) → Set (Option ℕ)} {A : DrawComp α} {B : α → DrawComp β}
    {mk : α → β → γ} {x : γ}
    (h : x ∈ OracleComp.supportWith possible (A >>= fun m => B m >>= fun c => pure (mk m c))) :
    ∃ m c, x = mk m c := by
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨m, -, c, -, rfl⟩ := h
  exact ⟨m, c, rfl⟩

/-- **The keys of one layer of `chainView` are chained**, for any moduli: every possible result of
`h ↦ (draw the masked exponents; draw the monomials under Nout h; return the key Nin h → Nout h)`,
mapped over `h < Γ`, is a list of `Γ` keys whose `h`-th key leaves `Nin h` and enters `Nout h`. -/
theorem keys_chained {P : SchemeParams} {π : TransitionParams} {Γ : ℕ} {Nin Nout : ℕ → ℕ}
    {x : ℕ → ℕ → Bool} {keys : List TransitionData}
    (hk : keys ∈ OracleComp.supportWith (fun _ => Set.univ) ((List.range Γ).mapM fun h => do
      let m ← drawMasked P (x h)
      let mons ← drawMonomials π (Nout h) m.2.1
      pure (⟨Nin h, Nout h, m.1, m.2.2, mons⟩ : TransitionData))) :
    keys.length = Γ ∧ ∀ h (hh : h < keys.length), keys[h].N = Nin h ∧ keys[h].N' = Nout h := by
  have hG := forall₂_of_mem_supportWith_mapM _ _ _ hk
  have hlen : keys.length = Γ := by simpa using hG.length_eq.symm
  refine ⟨hlen, fun h hh => ?_⟩
  have hkey := hG.get (by rw [List.length_range]; omega) hh
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_range] at hkey
  obtain ⟨m, mons, hk⟩ := exists_of_mem_supportWith_mk hkey
  rw [hk]
  exact ⟨rfl, rfl⟩

/-- **In every output of `chainView` with an evaluation key, the key has its shapes and the
transition keys form the chain of moduli**, with any answers to the requests, when the setup tests
pass: `L + 1` boundary moduli, `L` layers of `Γ` inner moduli, of `4t` encrypted key bits and of `Γ`
transition keys; the public key is `M_0`, the first boundary modulus; and the key `(ι, h)` leaves
`N_{ι,h}` and enters `N_{ι,h+1}`, the last one of a layer entering `M_{ι+1}`. It would catch an
off-by-one in the moduli of a transition key (entering `N_{ι,h}`, or leaving `N_{ι,h+1}`), a last key
of a layer that did not enter the next boundary modulus (`transitionsChained_toy` checks that the
predicate rejects such a key), missing or truncated moduli tables or key bits
(`transitionsChained_noTables`), or a public key other than `M_0` (`transitionsChained_wrongPk`).
The conclusion is conditional on an evaluation key (`v.evk = .key ek`), whose support is checked
in `chainView_supported_key`. (The kernel check of this proof takes about 20 seconds.) -/
theorem chainView_transitionsChained (S : LevelledSetup) (lam L : ℕ) (b : Bool)
    (hT : S.Tests lam) :
    ∀ v ∈ OracleComp.supportWith (fun _ => Set.univ) (S.chainView lam L b), ∀ ek : EvalKey,
      v.evk = .key ek → TransitionsChainedShaped (S.prm lam).t (S.prm lam).Gamma L v.pk ek := by
  intro v hv ek hek
  simp only [LevelledSetup.chainView, ite_eq_left hT, OracleComp.mem_supportWith_bind_iff] at hv
  generalize (S.prm lam).Gamma = Γ at hv ⊢
  obtain ⟨bnd, -, inn, -, hv⟩ := hv
  split at hv
  · next bnd' inn' _ _ =>
    simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hv
    obtain ⟨c, -, layers, hlayers, rfl⟩ := hv
    simp only [EvaluationKey.key.injEq] at hek
    subst hek
    have hF := forall₂_of_mem_supportWith_mapM _ _ _ hlayers
    have hlen := hF.length_eq
    rw [List.length_range] at hlen
    have hkeysΓ : ∀ ι < L, ((layers.map Prod.snd).getD ι []).length = Γ := by
      intro ι hι
      have hι' : ι < layers.length := by omega
      have hlayer := forall₂_getElem hF ι (by simpa using hι) hι'
      simp only [List.getElem_range] at hlayer
      rw [List.getD_eq_getElem _ _ (by simpa using hι'), List.getElem_map]
      exact (keys_chained (snd_mem_supportWith_pair hlayer)).1
    have hbits : ∀ ι < L, ((layers.map Prod.fst).getD ι []).length = 4 * (S.prm lam).t := by
      intro ι hι
      have hι' : ι < layers.length := by omega
      have hlayer := forall₂_getElem hF ι (by simpa using hι) hι'
      simp only [List.getElem_range] at hlayer
      rw [List.getD_eq_getElem _ _ (by simpa using hι'), List.getElem_map]
      exact length_of_mem_supportWith_drawKeyBits (fst_mem_supportWith_pair hlayer)
    refine ⟨by simp, by simp, fun ι hι => by simp [List.getD_eq_getElem?_getD, hι],
      by simp [hlen], hbits, by simp [hlen], hkeysΓ, by simp [List.getD_eq_getElem?_getD], ?_⟩
    intro ι hι h hh
    have hι' : ι < layers.length := by omega
    have hlayer := forall₂_getElem hF ι (by simpa using hι) hι'
    simp only [List.getElem_range] at hlayer
    obtain ⟨hklen, hkeys⟩ := keys_chained (snd_mem_supportWith_pair hlayer)
    set keys := layers[ι].2 with hlay
    have hh' : h < keys.length := by omega
    obtain ⟨hN, hN'⟩ := hkeys h hh'
    have htr : (layers.map Prod.snd).getD ι [] = keys := by
      rw [List.getD_eq_getElem _ _ (by simpa using hι'), List.getElem_map]
    simp only [chainModulus]
    rw [htr, List.getD_eq_getElem _ _ hh', hN, hN']
    refine ⟨?_, ?_⟩
    · simp [hh, hι, List.getD_eq_getElem?_getD]
    · by_cases h1 : h + 1 < Γ
      · simp [h1, hι, List.getD_eq_getElem?_getD]
      · simp [h1, hι, List.getD_eq_getElem?_getD]
  · have : v = _ := hv
    subst this
    cases hek

/-- A toy evaluation key with `t = 1`, `L = 1`, `Γ = 2`: boundary moduli `15, 77`, inner moduli
`21, 33`, `4t = 4` encrypted key bits, and transition keys `21 → 33 → 77` (the chain); its public key
is `M_0 = 15`. -/
def chainedKey : EvalKey :=
  { boundary := [15, 77], inner := [[21, 33]], keyBits := [[1, 1, 1, 1]],
    transitions := [[⟨21, 33, [], [], []⟩, ⟨33, 77, [], [], []⟩]] }

/-- The same key with an off-by-one: each transition key enters the modulus it leaves. -/
def offByOneKey : EvalKey :=
  { chainedKey with transitions := [[⟨21, 21, [], [], []⟩, ⟨33, 33, [], [], []⟩]] }

/-- The predicate holds on the chain and fails on the off-by-one (negative control). -/
theorem transitionsChained_toy :
    TransitionsChainedShaped 1 2 1 (.modulus 15) chainedKey ∧
      ¬ TransitionsChained 2 1 offByOneKey := by
  refine ⟨⟨rfl, rfl, fun ι hι => by interval_cases ι; rfl, rfl, fun ι hι => by interval_cases ι; rfl,
    rfl, fun ι hι => by interval_cases ι; rfl, rfl, ?_⟩, fun h => ?_⟩
  · intro ι hι h hh
    interval_cases ι
    interval_cases h <;> decide
  · have := (h 0 (by norm_num) 0 (by norm_num)).2
    revert this
    decide

/-- **Negative controls for the public modulus and the key bits**: the toy key with the public key
`M_1 = 77` (the last boundary modulus `M_L`, `L = 1`) in place of `M_0 = 15`, and the toy key
with no encrypted key bits in its layer, fail the predicate. -/
theorem transitionsChained_wrongPk :
    ¬ TransitionsChainedShaped 1 2 1 (.modulus 77) chainedKey ∧
      ¬ TransitionsChainedShaped 1 2 1 (.modulus 15) { chainedKey with keyBits := [[]] } := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := h.2.2.2.2.2.2.2.1
    simp only [chainedKey, PublicKey.modulus.injEq] at this
    revert this
    decide
  · have := h.2.2.2.2.1 0 (by norm_num)
    revert this
    decide

/-- **Negative control for the shapes** (gate 1b external audit, group 4, finding 4): the empty
evaluation key satisfies the chain of moduli at `L = 1`, `Γ = 2` (every comparison reads defaults,
`0 = 0`), but not the shapes (no moduli tables and no layer of transition keys). -/
theorem transitionsChained_empty :
    TransitionsChained 2 1 ⟨[], [], [], []⟩ ∧
      ∀ t pk, ¬ TransitionsChainedShaped t 2 1 pk ⟨[], [], [], []⟩ := by
  refine ⟨?_, fun t pk h => absurd h.1 (by simp)⟩
  intro ι hι h hh
  interval_cases ι
  interval_cases h <;> decide

/-- **A key with transition keys but no moduli tables** (gate 1 delta external audit, group 2,
finding F5 and instantiation 5): at `L = 1`, `Γ = 2`, the key `⟨[], [], [], [[z, z]]⟩` with
`z = ⟨0, 0, [], [], []⟩` has one layer of two transition keys, so it passes the earlier shape check
(the number of layers and of keys in each) and the chain of moduli (every endpoint lookup in the
empty tables returns the default `0`); it fails the predicate, which asks for `L + 1` boundary
moduli, `L` layers of `Γ` inner moduli and of `4t` key bits. -/
theorem transitionsChained_noTables :
    let z : TransitionData := ⟨0, 0, [], [], []⟩
    let ek : EvalKey := ⟨[], [], [], [[z, z]]⟩
    (ek.transitions.length = 1 ∧ (∀ ι < 1, (ek.transitions.getD ι []).length = 2) ∧
      TransitionsChained 2 1 ek) ∧
    ∀ t pk, ¬ TransitionsChainedShaped t 2 1 pk ek := by
  intro z ek
  refine ⟨⟨rfl, fun ι hι => by interval_cases ι; rfl, ?_⟩, fun t pk h => absurd h.1 (by simp [ek])⟩
  intro ι hι h hh
  interval_cases ι
  interval_cases h <;> decide

private def firstLayerPayload (v : View) :
    Option (ℕ × ℕ × List ℕ × List (List ℕ)) :=
  match v.evk with
  | .key ek => some (ek.boundary.getD 0 0, (ek.inner.getD 0 []).getD 0 0, ek.keyBits.getD 0 [],
      ((ek.transitions.getD 0 []).getD 0 default).y)
  | _ => none

/-- The first layer's key-bit encryptions use `M₀` and its first masked exponents use `N₀,₀`.
Keeping both current moduli in the projection pins the association to the source, so
using `M₁` or `N₀,₁` as the plaintext source changes the checked law. -/
private theorem chainView_first_plaintexts (S : LevelledSetup) (lam : ℕ) (b : Bool)
    (hT : S.Tests lam) (hΓ : 0 < (S.prm lam).Gamma) (o : SamplerRequest → PMF (Option ℕ)) :
    (OracleComp.evalWith o (S.chainView lam 1 b)).map firstLayerPayload =
      OracleComp.evalWith o (do
        let P := S.prm lam
        let bnd ← (List.range 2).mapM fun _ => drawModulus P.t (logLam lam)
        let inn ← (List.range 1).mapM fun _ => (List.range P.Gamma).mapM fun _ =>
          drawModulus P.t (logLam lam)
        match bnd.mapM id, inn.mapM (·.mapM id) with
        | some bnd, some inn =>
          let M := modOf (bnd.getD 0 (0, 0))
          let N := modOf ((inn.getD 0 []).getD 0 (0, 0))
          let keyBits ← drawKeyBits P.t N fun i => (decExpOne M).testBit i
          let masked ← drawMasked P fun i => (decExp N (S.tp lam).Q).testBit i
          pure (some (M, N, keyBits, masked.2.2))
        | _, _ => pure none) := by
  have hrange : List.range (S.prm lam).Gamma =
      0 :: (List.range ((S.prm lam).Gamma - 1)).map Nat.succ := by
    conv_lhs => rw [show (S.prm lam).Gamma = (S.prm lam).Gamma - 1 + 1 by omega]
    exact List.range_succ_eq_map
  simp only [LevelledSetup.chainView, ite_eq_left hT, OracleComp.evalWith_bind, PMF.map_bind]
  refine congrArg (PMF.bind (OracleComp.evalWith o _)) (funext fun bnd => ?_)
  refine congrArg (PMF.bind (OracleComp.evalWith o _)) (funext fun inn => ?_)
  cases bnd.mapM id with
  | none => simp only [OracleComp.evalWith_pure, PMF.pure_map, firstLayerPayload]
  | some _ =>
    cases inn.mapM (·.mapM id) with
    | none => simp only [OracleComp.evalWith_pure, PMF.pure_map, firstLayerPayload]
    | some _ =>
      simp only [show List.range (1 + 1) = [0, 1] by rfl, List.range_one, hrange,
        List.mapM_cons, List.mapM_nil, pure_bind, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
        PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map, List.map_cons, List.map_nil,
        firstLayerPayload, List.getD_cons_zero, ite_eq_left hΓ, PMF.bind_const]

private noncomputable def cappedSupport (q : SamplerRequest) : Set (Option ℕ) :=
  (ProbComp.eval q.sampler.run).support

private theorem capped_modulus_possible (S : LevelledSetup) (lam : ℕ) (hT : S.Tests lam)
    (d : BalancedModulus.Desc) (hd : d ∈ dcrPairs (S.prm lam).t) :
    some d.val ∈ OracleComp.supportWith cappedSupport (drawModulus (S.prm lam).t (logLam lam)) := by
  let t := (S.prm lam).t
  have ht : 1 ≤ t := Nat.le_trans (by decide : 1 ≤ 64) hT.t_ge
  have hv : 0 < logLam lam := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hcap : 0 < 32 * t * logLam lam ^ 2 := by positivity
  have ha (p : ℕ) (hp : p ∈ Finset.Ico (2 ^ (t - 1)) (2 ^ t)) :
      ProbComp.eval (primeAttempt t) p ≠ 0 := by
    rw [Sanity.Samplers.eval_primeAttempt t ht, ite_eq_left (Finset.mem_Ico.mp hp)]
    exact ENNReal.inv_ne_zero.mpr (by finiteness)
  obtain ⟨hp, hq⟩ := (Sanity.Assumptions.mem_dcrPairs d).mp hd
  have h₁ := Sanity.Samplers.mem_support_prime_run t (logLam lam) none d.p hcap
    (ha d.p hp) ⟨d.property.prime_fst, by simp⟩
  have h₂ := Sanity.Samplers.mem_support_prime_run t (logLam lam) (some d.p) d.q hcap
    (ha d.q hq) ⟨d.property.prime_snd, by simpa using d.property.fst_ne_snd.symm⟩
  simp only [drawModulus, drawPrime, OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query]
  refine ⟨some d.p, h₁, ?_⟩
  simp only [OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_query]
  exact ⟨some d.q, h₂, by simp⟩

private theorem constant_mapM_possible {α β : Type} {draw : DrawComp β} {value : β}
    (h : value ∈ OracleComp.supportWith cappedSupport draw) (xs : List α) :
    (xs.map fun _ => value) ∈ OracleComp.supportWith cappedSupport (xs.mapM fun _ => draw) := by
  induction xs with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.mapM_cons, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff]
    exact ⟨value, h, _, ih, rfl⟩

private theorem supported_then {α : Type} {A : DrawComp α} {B : α → DrawComp View} (a : α)
    {p : View → Prop} (ha : a ∈ OracleComp.supportWith cappedSupport A)
    (h : ∃ v ∈ OracleComp.supportWith cappedSupport (B a), p v) :
    ∃ v ∈ OracleComp.supportWith cappedSupport (A >>= B), p v := by
  obtain ⟨v, hs, hv⟩ := h
  exact ⟨v, OracleComp.mem_supportWith_bind_iff.mpr ⟨a, ha, hs⟩, hv⟩

private theorem cappedSupport_nonempty {α : Type} (draw : DrawComp α) :
    (OracleComp.supportWith cappedSupport draw).Nonempty := by
  change (OracleComp.supportWith (fun q => (ProbComp.eval q.sampler.run).support) draw).Nonempty
  rw [← Sanity.Samplers.support_run]
  exact PMF.support_nonempty _

/-- A balanced pair of the setup's prime length can occur at every modulus draw. This gives
positive probability to an ordinary evaluation key for any number of layers. An always-dummy
branch has no such supported output. -/
private theorem chainView_supported_key (S : LevelledSetup) (lam L : ℕ) (b : Bool) (hT : S.Tests lam)
    (d : BalancedModulus.Desc) (hd : d ∈ dcrPairs (S.prm lam).t) :
    ∃ v ∈ (ProbComp.eval (DrawComp.run (S.chainView lam L b))).support, ∃ ek, v.evk = .key ek := by
  rw [Sanity.Samplers.support_run]
  change ∃ v ∈ OracleComp.supportWith cappedSupport (S.chainView lam L b), ∃ ek, v.evk = .key ek
  simp only [LevelledSetup.chainView, ite_eq_left hT]
  have hmod := capped_modulus_possible S lam hT d hd
  generalize (S.prm lam).Gamma = Γ
  let bnd := (List.range (L + 1)).map fun _ => some d.val
  let row := (List.range Γ).map fun _ => some d.val
  let inn := (List.range L).map fun _ => row
  have hsome (xs : List ℕ) :
      (xs.map fun _ => some d.val).mapM id = some (xs.map fun _ => d.val) := by
    rw [List.mapM_map]
    exact List.mapM_pure
  have hb : bnd.mapM id = some ((List.range (L + 1)).map fun _ => d.val) := hsome _
  have hi : inn.mapM (·.mapM id) = some ((List.range L).map fun _ =>
      (List.range Γ).map fun _ => d.val) := by
    rw [show inn = (List.range L).map (fun _ => row) from rfl, List.mapM_map]
    change ((List.range L).mapM fun _ => row.mapM id) = _
    rw [show row.mapM id = some ((List.range Γ).map fun _ => d.val) from hsome _]
    exact List.mapM_pure (m := Option)
  refine supported_then bnd (constant_mapM_possible hmod _) ?_
  refine supported_then inn (constant_mapM_possible (constant_mapM_possible hmod _) _) ?_
  simp only [hb, hi]
  refine supported_then _ (cappedSupport_nonempty _).choose_spec ?_
  refine supported_then _ (cappedSupport_nonempty _).choose_spec ?_
  simp only [OracleComp.supportWith_pure, Set.mem_singleton_iff, exists_eq_left]
  exact ⟨_, rfl⟩

end LevelledHE.Sanity.Chain

end
