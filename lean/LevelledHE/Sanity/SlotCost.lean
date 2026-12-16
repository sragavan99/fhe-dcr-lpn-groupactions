module

public import LevelledHE.Defs.SlotCost
public import LevelledHE.Sanity.Samplers
public import LevelledHE.Sanity.Params

/-!
# Sanity checks for `Defs/SlotCost.lean` (`lem:slot-cost` with drawn lift coins, `252fd8d2`)

- **The drawn coins are the lane's coins** (`Defs/Levelled.lean`): the coins of a decryption
  polynomial are `decCoinsOf` of `drawDecCoinList` (`drawDecCoins_eq`), and the two coin lists of a
  slot give exactly the lane's slot coins `drawSlotCoins`: two independent decryption polynomials for
  a NAND gate, one and the zero coins for an identity gate, zero coins for a constant gate
  (`drawSlotCoinLists_nand`, `_id`, `_const`; `decCoinsOf_zeroCoinList`).
- **The whole drawn computations against independently composed draws** (gate 1 delta external
  audit, group 1, finding 4): `slotDrawn` is, as a run program, the lane's `drawSlotCoins` followed
  by `slotOutput`, for every gate (`slotDrawn_eq_lane`), written out for a NAND slot on equal
  operands as two independent `drawDecCoins` (`slotDrawn_nand_eq`); `decPolyDrawn` is the lane's
  `drawDecCoins` followed by `decPoly` (`decPolyDrawn_eq_lane`); `readDrawn` is one `drawField` per
  variable of `r` followed by `liftedRead`, `residuePoly` and `coeffsOn` (`readDrawn_eq_composed`).
  A `slotDrawn` that passed its first coin list twice fails `slotDrawn_nand_eq` at the proof, and
  fails the equality wherever the slot's output depends on its second coin table (the audit's
  example 4, at a toy key that the setup's parameters cannot reach; not reproduced here).
- **Every outcome of a drawn computation is a supported input with given coins**: on the supported
  inputs without coins (`ReadDrawnSupported`, `DecPolyDrawnSupported`, `SlotDrawnSupported`), every
  coin list that the capped field sampler can draw is in range, so the drawn computation is the
  computation with given coins at a supported input (`readDrawn_outcome`, `decPolyDrawn_outcome`,
  `slotDrawn_outcome`), from the general fact that coins drawn by the capped field sampler for a
  positive `r` (fallback `0` included) are below `r` (`forall₂_of_mem_mapM_drawField`) and that the
  primes of `ℛ` are positive.
- **Negative control**: drawing each coin as `⌈log r⌉` raw fair bits (`drawDecCoinListRaw`, the
  plausible "uniform from fair bits" without the field sampler's rejection) can draw the coin `3`
  at `r = 3` (toy parameters `coinπ3`, `ℛ = {3}`), out of range, while the capped field sampler
  never does (`drawDecCoinList_coinπ3`, `mutant_drawDecCoinListRaw`).

Not checked here: the time bounds, which are the statement `lem:slot-cost` itself.
-/

@[expose] public section

namespace LevelledHE.Sanity.SlotCost

open Cslib Cslib.Probability LevelledHE LevelledHE.Sanity.Samplers

/-! ### The drawn coins are the lane's coins -/

/-- The lane's coins of a decryption polynomial are `decCoinsOf` of `drawDecCoinList`. -/
theorem drawDecCoins_eq (π : TransitionParams) :
    drawDecCoins π = decCoinsOf π <$> drawDecCoinList π := by
  simp [drawDecCoins, drawDecCoinList, map_eq_bind_pure_comp]

/-- The zero coin list is read as the zero coins of the lane. -/
theorem decCoinsOf_zeroCoinList (π : TransitionParams) :
    decCoinsOf π (zeroCoinList π) = zeroDecCoins π := by
  funext P r v
  apply Fin.ext
  simp [decCoinsOf, zeroDecCoins, zeroCoinList, List.getD_eq_getElem?_getD]

/-- The coins of a slot from its two coin lists, as `slotComputation` reads them. -/
noncomputable def slotCoinsOfLists (π : TransitionParams) (c : List ℕ × List ℕ) : SlotCoins π :=
  ![decCoinsOf π c.1, decCoinsOf π c.2]

/-- **A NAND slot draws the lane's coins**: two independent decryption polynomials' coins. -/
theorem drawSlotCoinLists_nand (π : TransitionParams) (c₁ c₂ i j : ℕ) :
    slotCoinsOfLists π <$> drawSlotCoinLists π (.nand c₁ c₂) = drawSlotCoins π (.nand i j) := by
  simp [drawSlotCoinLists, drawSlotCoins, drawDecCoins_eq, slotCoinsOfLists, map_eq_bind_pure_comp]

/-- **An identity slot draws the lane's coins**: one decryption polynomial's coins, zero coins for
the other. -/
theorem drawSlotCoinLists_id (π : TransitionParams) (c i : ℕ) :
    slotCoinsOfLists π <$> drawSlotCoinLists π (.id c) = drawSlotCoins π (.id i) := by
  simp [drawSlotCoinLists, drawSlotCoins, drawDecCoins_eq, slotCoinsOfLists, map_eq_bind_pure_comp,
    decCoinsOf_zeroCoinList]

/-- **A constant slot draws no coins**, as the lane's. -/
theorem drawSlotCoinLists_const (π : TransitionParams) (b b' : Bool) :
    slotCoinsOfLists π <$> drawSlotCoinLists π (.const b) = drawSlotCoins π (.const b') := by
  simp only [drawSlotCoinLists, drawSlotCoins, slotCoinsOfLists, decCoinsOf_zeroCoinList,
    map_pure]
  congr 1
  funext i
  fin_cases i <;> rfl

/-! ### The whole drawn computations, against independently composed draws

Gate 1 delta, external audit, group 1, finding 4: the helper identities above concern
`drawSlotCoinLists` only, and `slotDrawn_outcome` its support; neither sees which coin lists
`slotDrawn` passes to `slotComputation` (substituting `coins.1, coins.1` for `coins.1, coins.2`
leaves both intact). The equalities below are about the drawn computations themselves, as
**equalities of the run programs** (`ProbComp` terms, hence of their laws), against a right side
composed independently from the lane's primitives: the lane's `drawSlotCoins` followed by
`slotOutput`; the field draws `drawField` per variable followed by `liftedRead`, `residuePoly` and
`coeffsOn`; the lane's `drawDecCoins` followed by `decPoly`.

What they separate. Under the mutant `coins.1, coins.1` in `slotDrawn`, the left side of
`slotDrawn_nand_eq` becomes the lane's draw followed by `slotOutput … ![coins 0, coins 0]`; the proof
below no longer applies (the goal left is exactly "shared coins = independent coins"), and the
equality itself fails as soon as the slot's output depends on the second coin table at the given
input. That dependence is the paper's formula, not a property of the programs: the external audit's
example 4 exhibits it on the underlying formulas (a NAND slot on equal operands at a toy key,
`t = 3`, `N = N' = 35`, returns `1222` with probability `2p(1-p) > 0` with independent lists, and
with probability `0` with one shared list). It is not reproduced here: `slotDrawn` takes its
transition parameters from the setup (`S.tp λ`), so the toy key is out of its reach, and at a
setup's parameters `slotOutput` is a product over sets drawn from `V` variables (`V = 1146` at
the exhibit at `λ = 0`, `Sanity/Params.lean`), with the Möbius coefficients, residue polynomials
and discrete logarithms of a slot at a nonempty `ℛ`, beyond a quick check (as noted in
`Sanity/LevelledMachines.lean`). -/

/-- The lane's gate of a slot's gate (the wire indices are irrelevant to the coins). -/
def laneGateOf : SlotGate → LevelGate
  | .nand _ _ => .nand 0 1
  | .id _ => .id 0
  | .const b => .const b

/-- **The whole drawn slot is the lane's coin draw followed by the slot output**, for every gate:
`slotDrawn` runs exactly the program "draw the slot's coins as the lane's `drawSlotCoins` does, then
output `slotOutput` of the public part on them". -/
theorem slotDrawn_eq_lane (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (gate : SlotGate) :
    S.slotDrawn (lam, d, gate) =
      DrawComp.run (do
        let coins ← drawSlotCoins (S.tp lam) (laneGateOf gate)
        pure (slotOutput (d.toPublic (S.tp lam)) gate coins)) := by
  cases gate with
  | nand c₁ c₂ =>
    simp [LevelledSetup.slotDrawn, LevelledSetup.slotComputation, drawSlotCoinLists, laneGateOf,
      drawSlotCoins, drawDecCoins_eq, map_eq_bind_pure_comp]
  | id c =>
    simp [LevelledSetup.slotDrawn, LevelledSetup.slotComputation, drawSlotCoinLists, laneGateOf,
      drawSlotCoins, drawDecCoins_eq, map_eq_bind_pure_comp, decCoinsOf_zeroCoinList]
  | const b =>
    simp only [LevelledSetup.slotDrawn, LevelledSetup.slotComputation, drawSlotCoinLists,
      laneGateOf, drawSlotCoins, decCoinsOf_zeroCoinList, pure_bind]
    congr 3
    funext i
    fin_cases i <;> rfl

/-- **A NAND slot on equal operands** (the case of the audit's example 4), written out: two
independent draws of a decryption polynomial's coins, by the lane's `drawDecCoins`, the first for
`Φ_{c}` in the first factor and the second for `Φ_{c}` in the second; then `slotOutput`. With one
coin list used twice in `slotDrawn` the two factors would share their coins. -/
theorem slotDrawn_nand_eq (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (c : ℕ) :
    S.slotDrawn (lam, d, .nand c c) =
      DrawComp.run (do
        let c₀ ← drawDecCoins (S.tp lam)
        let c₁ ← drawDecCoins (S.tp lam)
        pure (slotOutput (d.toPublic (S.tp lam)) (.nand c c) ![c₀, c₁])) := by
  rw [slotDrawn_eq_lane]
  simp [laneGateOf, drawSlotCoins]

/-- **The whole drawn decryption polynomial is the lane's coin draw followed by `Φ_c`**:
`decPolyDrawn` runs exactly "draw the coins of one decryption polynomial as the lane's
`drawDecCoins` does, then output the coefficients of `decPoly` of the public part at `c`". -/
theorem decPolyDrawn_eq_lane (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (c : ℕ) :
    S.decPolyDrawn (lam, d, c) =
      DrawComp.run (do
        let coins ← drawDecCoins (S.tp lam)
        pure (coeffsOn (S.tp lam)
          (decPoly (d.toPublic (S.tp lam)) (c : ZMod (d.N ^ 2)) coins))) := by
  simp [LevelledSetup.decPolyDrawn, LevelledSetup.decPolyComputation, drawDecCoins_eq,
    map_eq_bind_pure_comp]

/-- `readDrawn` draws one coin per indicator of `r` in `varTriplesOf` order and forms the lifted
read `Y` of `𝛚`. Its result lists the coefficients of `β_{r,s}(Y)` for `s = 0, …, r - 1`. -/
theorem readDrawn_eq_composed (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (r : ℕ)
    (ω : List ℕ) :
    S.readDrawn (lam, d, r, ω) =
      DrawComp.run (do
        let coins ← (varTriplesOf (S.tp lam) r).mapM fun _ => drawField (S.tp lam).t r
        let Y := liftedRead (d.toPublic (S.tp lam)) r (fun i => ((ω.getD i 0 : ℕ) : ZMod r))
          (readCoinsOf (S.tp lam) r coins)
        pure ((List.range r).map fun s => coeffsOn (S.tp lam) (residuePoly (S.tp lam) r s Y))) := by
  simp only [LevelledSetup.readDrawn, LevelledSetup.readComputation, drawReadCoins]

/-- The joint output of a NAND slot uses both independent lift tapes, even on equal operands. -/
theorem slot_drawn_coefficients_nand (S : LevelledSetup) (d : TransitionData) :
    S.slotDrawnWithCoefficients (0, d, .nand 2 2) =
      DrawComp.run (do
        let first ← drawDecCoinList (S.tp 0)
        let second ← drawDecCoinList (S.tp 0)
        pure (S.slotComputationWithCoefficients (0, d, .nand 2 2, first, second))) := by
  simp [LevelledSetup.slotDrawnWithCoefficients, drawSlotCoinLists]

/-! ### Every outcome of a drawn computation is a supported input with given coins -/

/-- The capped field sampler for `r > 0` returns, after its fallback `0`, a value below `r`. -/
theorem getD_lt_of_mem_field {t r : ℕ} (hr : 0 < r) {o : Option ℕ}
    (ho : o ∈ (ProbComp.eval (SamplerRequest.field t r).sampler.run).support) : o.getD 0 < r := by
  cases o with
  | none => simpa using hr
  | some a =>
    simp only [Option.getD_some]
    rw [ProbComp.support_eval] at ho
    unfold CappedSampler.run at ho
    let _ := (SamplerRequest.field t r).sampler.decGood
    exact (OracleComp.mem_supportWith_retry ho).1

/-- **Coins drawn by the capped field sampler are in range**: drawing one coin per key `k` with the
capped field sampler for the prime `rOf k > 0` gives a list with the coin of `k` below `rOf k`. -/
theorem forall₂_of_mem_mapM_drawField {κ : Type} (t : ℕ) (rOf : κ → ℕ) :
    ∀ (keys : List κ), (∀ k ∈ keys, 0 < rOf k) →
    ∀ vals ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (keys.mapM fun k => drawField t (rOf k)),
      List.Forall₂ (fun x k => x < rOf k) vals keys := by
  intro keys
  induction keys with
  | nil => intro _ vals hv; simp at hv; subst hv; exact List.Forall₂.nil
  | cons k ks ih =>
    intro hpos vals hv
    simp only [List.mapM_cons, OracleComp.mem_supportWith_bind_iff, drawField,
      OracleComp.supportWith_query, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hv
    obtain ⟨x, ⟨o, ho, hx⟩, xs, hxs, rfl⟩ := hv
    subst hx
    exact List.Forall₂.cons (getD_lt_of_mem_field (hpos k (by simp)) ho)
      (ih (fun k' hk' => hpos k' (by simp [hk'])) xs hxs)


/-- Every prime of `ℛ` at `λ` is positive (it is at least `3`). -/
theorem pos_of_mem_R (S : LevelledSetup) (lam r : ℕ) (hr : r ∈ (S.tp lam).R) : 0 < r := by
  have hr' : r ∈ (S.prm lam).Rlist := by
    simpa [LevelledSetup.tp, SchemeParams.toTransitionParams] using hr
  rw [LevelledSetup.prm, Sanity.Params.Rlist_eq] at hr'
  have h := (Sanity.Params.takeUntilProductExceeds_prefix _ _).subset hr'
  rw [List.mem_filter, List.mem_range'_1] at h
  omega

/-- The prime of every coin key of a decryption polynomial at `λ` is positive. -/
theorem pos_of_mem_decCoinKeys (S : LevelledSetup) (lam : ℕ) (k : ℕ × ℕ × (ℕ × ℕ × ℕ))
    (hk : k ∈ decCoinKeys (S.tp lam)) : 0 < k.2.1 := by
  simp only [decCoinKeys, List.mem_flatMap, List.mem_map] at hk
  obtain ⟨P, -, r, hr, v, -, rfl⟩ := hk
  exact pos_of_mem_R S lam r (by simpa [rList] using hr)

/-- Zero coins are in range for positive primes. -/
theorem forall₂_zero {κ : Type} (rOf : κ → ℕ) :
    ∀ keys : List κ, (∀ k ∈ keys, 0 < rOf k) →
      List.Forall₂ (fun x k => x < rOf k) (keys.map fun _ => 0) keys
  | [], _ => List.Forall₂.nil
  | k :: ks, h => List.Forall₂.cons (h k (by simp))
      (forall₂_zero rOf ks fun k' hk' => h k' (by simp [hk']))

/-- **Every outcome of the drawn decryption polynomial is a supported input with given coins**: on a
supported input, every coin list that the capped field sampler can draw is in range. -/
theorem decPolyDrawn_outcome (S : LevelledSetup) (a : ℕ × TransitionData × ℕ)
    (ha : a ∈ S.DecPolyDrawnSupported ()) (coins : List ℕ)
    (hc : coins ∈ (ProbComp.eval (DrawComp.run (drawDecCoinList (S.tp a.1)))).support) :
    (a.1, a.2.1, a.2.2, coins) ∈ S.DecPolySupported () := by
  obtain ⟨lam, d, c⟩ := a
  obtain ⟨h1, h2, h3⟩ := ha
  rw [support_run] at hc
  exact ⟨h1, h2, h3, forall₂_of_mem_mapM_drawField (S.tp lam).t
    (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1) _ (pos_of_mem_decCoinKeys S lam) coins hc⟩

/-- **Every outcome of the drawn slot is a supported input with given coins.** -/
theorem slotDrawn_outcome (S : LevelledSetup) (a : ℕ × TransitionData × SlotGate)
    (ha : a ∈ S.SlotDrawnSupported ()) (coins : List ℕ × List ℕ)
    (hc : coins ∈ (ProbComp.eval (DrawComp.run (drawSlotCoinLists (S.tp a.1) a.2.2))).support) :
    (a.1, a.2.1, a.2.2, coins.1, coins.2) ∈ S.SlotSupported () := by
  obtain ⟨lam, d, gate⟩ := a
  obtain ⟨h1, h2, h3⟩ := ha
  have hz := forall₂_zero (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1) _ (pos_of_mem_decCoinKeys S lam)
  have hd := forall₂_of_mem_mapM_drawField (S.tp lam).t (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1) _
    (pos_of_mem_decCoinKeys S lam)
  rw [support_run] at hc
  refine ⟨h1, h2, h3, ?_⟩
  cases gate with
  | nand c₁ c₂ =>
    simp only [drawSlotCoinLists, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hc
    exact ⟨hd x hx, hd y hy⟩
  | id c =>
    simp only [drawSlotCoinLists, OracleComp.mem_supportWith_bind_iff,
      OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
    obtain ⟨x, hx, rfl⟩ := hc
    exact ⟨hd x hx, hz⟩
  | const b =>
    simp only [drawSlotCoinLists, OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
    subst hc
    exact ⟨hz, hz⟩

/-- The coins of a lifted read at `r > 0` drawn by the capped field sampler are below `r`. -/
theorem readCoins_inRange (π : TransitionParams) (r : ℕ) (hr : 0 < r) :
    ∀ vals ∈ OracleComp.supportWith
      (fun q => (ProbComp.eval (SamplerRequest.sampler q).run).support) (drawReadCoins π r),
      List.Forall₂ (fun x _ => x < r) vals (varTriplesOf π r) :=
  forall₂_of_mem_mapM_drawField π.t (fun _ => r) _ (fun _ _ => hr)

/-- **Every outcome of the drawn lifted read is a supported input with given coins.** -/
theorem readDrawn_outcome (S : LevelledSetup) (lam : ℕ) (d : TransitionData) (r : ℕ) (ω : List ℕ)
    (ha : (lam, d, r, ω) ∈ S.ReadDrawnSupported ()) (coins : List ℕ)
    (hc : coins ∈ (ProbComp.eval (DrawComp.run (drawReadCoins (S.tp lam) r))).support) :
    (lam, d, r, ω, coins) ∈ S.ReadSupported () := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  have hp := pos_of_mem_R S lam r h3
  have hf : List.Forall₂ (fun x _ => x < r) coins (varTriplesOf (S.tp lam) r) := by
    rw [support_run] at hc
    generalize S.tp lam = π at hc ⊢
    exact readCoins_inRange π r hp coins hc
  exact ⟨h1, h2, h3, h4, h5, hf⟩


/-! ### Negative control: raw fair bits instead of the field sampler -/

/-- A toy parameter set with `ℛ = {3}`, `d_3 = 1`: two lift coins per decryption polynomial. -/
def coinπ3 : TransitionParams :=
  { t := 1, Kstar := 0, T := 0, w := fun _ => 0, P := {5}, R := {3}, d := fun _ => 1,
    W := fun _ => 0 }

/-- Its two coin keys: `(5, 3, z_{3,0,1})` and `(5, 3, z_{3,0,2})`. -/
theorem decCoinKeys_coinπ3 : decCoinKeys coinπ3 = [(5, 3, (3, 0, 1)), (5, 3, (3, 0, 2))] := by
  simp [decCoinKeys, pList, rList, coinπ3, varTriplesOf, List.range'_succ]

/-- Mutant: each coin drawn as `⌈log r⌉` raw fair bits, without the field sampler's rejection. -/
noncomputable def drawDecCoinListRaw (π : TransitionParams) : DrawComp (List ℕ) :=
  (decCoinKeys π).mapM fun k => drawBits (Nat.clog 2 k.2.1)

/-- **With the capped field sampler, the coins are in range** at `coinπ3` (both below `3`). -/
theorem drawDecCoinList_coinπ3 (coins : List ℕ)
    (hc : coins ∈ (ProbComp.eval (DrawComp.run (drawDecCoinList coinπ3))).support) :
    LevelledSetup.DecCoinsInRange coinπ3 coins := by
  rw [support_run] at hc
  refine forall₂_of_mem_mapM_drawField coinπ3.t (fun k : ℕ × ℕ × (ℕ × ℕ × ℕ) => k.2.1) _ ?_ coins hc
  rw [decCoinKeys_coinπ3]
  simp

/-- **The raw-bits mutant is told apart**: it can draw the coin `3`, out of range for `r = 3`. -/
theorem mutant_drawDecCoinListRaw :
    [3, 0] ∈ (ProbComp.eval (DrawComp.run (drawDecCoinListRaw coinπ3))).support ∧
      ¬ LevelledSetup.DecCoinsInRange coinπ3 [3, 0] := by
  refine ⟨?_, ?_⟩
  · rw [support_run]
    unfold drawDecCoinListRaw
    rw [decCoinKeys_coinπ3]
    simp only [List.mapM_cons, List.mapM_nil, OracleComp.mem_supportWith_bind_iff, drawBits,
      OracleComp.supportWith_query, OracleComp.supportWith_pure, Set.mem_singleton_iff,
      show Nat.clog 2 3 = 2 by norm_num]
    exact ⟨3, ⟨some 3, mem_support_bits_run 2 3 (by norm_num), rfl⟩, [0],
      ⟨0, ⟨some 0, mem_support_bits_run 2 0 (by norm_num), rfl⟩, [], rfl, rfl⟩, rfl⟩
  · simp [LevelledSetup.DecCoinsInRange, decCoinKeys_coinπ3]

end LevelledHE.Sanity.SlotCost

end
