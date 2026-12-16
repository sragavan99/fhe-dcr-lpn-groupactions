module

public import LevelledHE.Lib.KDM.Program
public import LevelledHE.Lib.Closed.DerivedDraws
public import LevelledHE.Lib.SecureAlt.ExactSamplers
public import LevelledHE.Lib.Paillier.Algebra
public import LevelledHE.Lib.Slots.SlotPlaintext
public import LevelledHE.Statements.lem_derived_bits
public import CslibFrontier.Probability.PMF.Union
public import CslibFrontier.Probability.PMF.BindFailure
public import CslibFrontier.Probability.PMF.EventBind

@[expose] public section

namespace LevelledHE.Lib.KDM

open Cslib Cslib.Probability
open scoped ENNReal BigOperators

private theorem scale_half_res {N : ℕ} [NeZero N] (hN : 1 < N) (hodd : Odd N) (b : Bool) :
    res (((N - 2 : ℕ) : ℤ) * ((N / 2 * b.toNat : ℕ) : ℤ)) N = b.toNat := by
  cases b
  · simp [res]
  · have hscale : (N - 2) * (N / 2) = 1 + N * (N / 2 - 1) := by
      obtain ⟨k, hk⟩ := hodd
      have hk₀ : k ≠ 0 := by omega
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
      have hn : N = 2 * l + 3 := by omega
      have hdiv : N / 2 = l + 1 := by omega
      have hsub : N - 2 = 2 * l + 1 := by omega
      rw [hdiv, hsub, hn, Nat.add_sub_cancel]
      ring
    have hcast : (1 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    simp only [Bool.toNat_true, mul_one]
    rw [← Nat.cast_mul, hscale, res, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by decide : (0 : ℤ) ≤ 1) hcast]
    rfl

/-- On a successful interval read, multiplying a fresh unit into the randomizer
gives the exponent bit encryption after the Paillier rescaling. -/
theorem rerandomizeDerived_shift (hp : Statements.lem_paillier)
    {t N c : ℕ} [NeZero N] (ht : 3 ≤ t) (hN : IsModulus t N) {b : Bool}
    (hc : IsUnit (c : ZMod (N ^ 2))) (hm : plaintext N (c : ZMod (N ^ 2)) = N / 2 * b.toNat) :
    ∃ r : (ZMod (N ^ 2))ˣ, ∀ υ : (ZMod (N ^ 2))ˣ,
      rerandomizeDerived N c (υ : ZMod (N ^ 2)).val =
        (encrypt N (b.toNat : ℤ) ((r * υ : (ZMod (N ^ 2))ˣ) : ZMod (N ^ 2))).val := by
  obtain ⟨hpos, hodd⟩ := Lib.Paillier.one_lt_and_odd_of_isModulus ht hN
  let : NeZero (N ^ 2) := ⟨pow_ne_zero _ (NeZero.ne N)⟩
  let u := hc.unit
  have hu : IsPlaintext N (u : ZMod (N ^ 2)) (N / 2 * b.toNat) := by
    rw [show (u : ZMod (N ^ 2)) = c from hc.unit_spec, ← hm]
    apply Lib.Slots.isPlaintext_plaintext
    rw [← hc.unit_spec]
    exact (hp t N ht hN).2.1 u |>.exists
  have hpow := Lib.Paillier.isPlaintext_zpow (hp t N ht hN).1 hu ((N - 2 : ℕ) : ℤ)
  rw [zpow_natCast, scale_half_res hpos hodd] at hpow
  obtain ⟨hb, r, hr, hspec⟩ := hpow
  have hb' : res (b.toNat : ℤ) N = b.toNat := by
    rw [Lib.Paillier.res_eq_val, Int.cast_natCast, ZMod.val_natCast_of_lt hb]
  refine ⟨hr.unit, fun υ => ?_⟩
  have hrep : (c : ZMod (N ^ 2)) ^ (N - 2) =
      (1 + (N : ZMod (N ^ 2))) ^ b.toNat * r ^ N := by
    exact (congrArg (fun e : ZMod (N ^ 2) => e ^ (N - 2)) hc.unit_spec).symm.trans hspec
  simp only [rerandomizeDerived, ZMod.natCast_zmod_val, encrypt, hb', Units.val_mul, hr.unit_spec,
    mul_pow, ← mul_assoc, hrep]

/-- Independent encryptions of the exponent bits given a modulus. -/
noncomputable def exactBitCiphertexts (π : TransitionParams) (N : ℕ) [NeZero (N ^ 2)] :
    PMF (Fin (4 * π.t) → ℕ) :=
  (PMF.uniformOfFintype (Fin (4 * π.t) → (ZMod (N ^ 2))ˣ)).map
    (fun ρ i => (encrypt N ((exponentBits π N i).toNat : ℤ) (ρ i)).val)

/-- Exact unit draws conditional on all the lift coins. -/
noncomputable def rerandomizedCiphertexts {π : TransitionParams} (pub : TransitionPublic π) [NeZero (pub.N ^ 2)]
    (coins : Fin (4 * π.t) → ReadCoins π 3) : PMF (Fin (4 * π.t) → ℕ) :=
  (PMF.uniformOfFintype (Fin (4 * π.t) → (ZMod (pub.N ^ 2))ˣ)).map
    (fun ρ i => rerandomizeDerived pub.N (derivedBit pub i (coins i))
      ((ρ i : (ZMod (pub.N ^ 2))ˣ) : ZMod (pub.N ^ 2)).val)

/-- The conditional law is that of fresh encryptions when all reads pass their interval checks. -/
theorem rerandomizedCiphertexts_eq_of_intervals (hp : Statements.lem_paillier)
    (hd : Statements.lem_derived_bits) {α θ δ' : ℚ} {lam : ℕ}
    (htests : SetupTests α θ δ' lam)
    {key : TransitionKey (params α θ δ' lam).toTransitionParams} (hkey : key.IsClosed)
    [NeZero (key.pub.N ^ 2)]
    (coins : Fin (4 * (params α θ δ' lam).t) →
      ReadCoins (params α θ δ' lam).toTransitionParams 3)
    (hcoins : ∀ i, IntervalEvent key 3 (derivedBitRead key.pub i (coins i))) :
    rerandomizedCiphertexts key.pub coins =
      exactBitCiphertexts (params α θ δ' lam).toTransitionParams key.pub.N := by
  let π := (params α θ δ' lam).toTransitionParams
  let N := key.pub.N
  have hN : IsModulus π.t N := hkey.1.modulus
  have ht : 3 ≤ π.t := by
    have h : 64 ≤ π.t := htests.t_ge
    omega
  let : NeZero N := ⟨(zero_lt_one.trans (Lib.Paillier.one_lt_and_odd_of_isModulus ht hN).1).ne'⟩
  have h (i : Fin (4 * π.t)) := (hd α θ δ' lam htests key hkey i).1 (coins i)
  have hshift (i : Fin (4 * π.t)) :=
    rerandomizeDerived_shift hp ht hN (h i).2.2.1 ((h i).2.2.2.2 (hcoins i)).2.1
  choose r hr using hshift
  let e : (Fin (4 * π.t) → (ZMod (N ^ 2))ˣ) ≃ (Fin (4 * π.t) → (ZMod (N ^ 2))ˣ) :=
    Equiv.piCongrRight fun i => Equiv.mulLeft (r i)
  unfold rerandomizedCiphertexts exactBitCiphertexts
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv e, _root_.PMF.map_comp]
  apply congrArg (PMF.uniformOfFintype (Fin (4 * π.t) → (ZMod (N ^ 2))ˣ)).map
  funext ρ i
  exact hr i (ρ i)

private theorem uniform_lift_coordinates {π : TransitionParams} (i : Fin (4 * π.t)) :
    (PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)).map (fun coins => coins i) =
      PMF.uniformOfFintype (ReadCoins π 3) :=
  PMF.uniformOfFintype_pi_map_eval i

/-- The exact lift-coin vector violates some interval with probability at most eight t over Xi. -/
theorem interval_failure_le (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {key : TransitionKey (params α θ δ' lam).toTransitionParams} (hkey : key.IsClosed) :
    let P := params α θ δ' lam
    ((PMF.uniformOfFintype (Fin (4 * P.t) → ReadCoins P.toTransitionParams 3)).toOuterMeasure
      {coins | ¬ ∀ i, IntervalEvent key 3 (derivedBitRead key.pub i (coins i))}).toReal ≤
        8 * (P.t : ℝ) / P.Xi := by
  classical
  dsimp only
  let π := (params α θ δ' lam).toTransitionParams
  let μ := PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)
  let failure (i : Fin (4 * π.t)) : Set (Fin (4 * π.t) → ReadCoins π 3) :=
    {coins | ¬ IntervalEvent key 3 (derivedBitRead key.pub i (coins i))}
  have hu (i : Fin (4 * π.t)) :
      (μ.toOuterMeasure (failure i)).toReal ≤ 2 / ((params α θ δ' lam).Xi : ℝ) := by
    have h := (hd α θ δ' lam htests key hkey i).2
    have he : μ.toOuterMeasure (failure i) = (PMF.uniformOfFintype (ReadCoins π 3)).toOuterMeasure
        {u | ¬ IntervalEvent key 3 (derivedBitRead key.pub i u)} := by
      rw [← uniform_lift_coordinates i, _root_.PMF.toOuterMeasure_map_apply]
      rfl
    exact ((congrArg ENNReal.toReal he).trans_le h.1).trans h.2.le
  have h := PMF.toOuterMeasure_toReal_le_card_mul μ Finset.univ failure
    (E := {coins | ¬ ∀ i, IntervalEvent key 3 (derivedBitRead key.pub i (coins i))})
    (fun coins hc => by
      obtain ⟨i, hi⟩ := not_forall.mp hc
      exact ⟨i, Finset.mem_univ i, hi⟩) (fun i _ => hu i)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat] at h
  refine h.trans_eq ?_
  change (4 * (π.t : ℝ)) * (2 / ((params α θ δ' lam).Xi : ℝ)) =
    8 * (π.t : ℝ) / ((params α θ δ' lam).Xi : ℝ)
  ring

private theorem exactEval_finRange {A B : Type} [Fintype A] [Nonempty A] {n : ℕ}
    (draw : Fin n → DrawComp B) (f : Fin n → A → B)
    (h : ∀ i, (draw i).exactEval = (PMF.uniformOfFintype A).map (f i)) :
    ((List.finRange n).mapM draw).exactEval =
      (PMF.uniformOfFintype (Fin n → A)).map (fun u => List.ofFn fun i => f i (u i)) := by
  let e : Fin (List.finRange n).length ≃ Fin n := finCongr List.length_finRange
  let v : (Fin (List.finRange n).length → A) ≃ (Fin n → A) :=
    Equiv.piCongrLeft' (fun _ => A) e
  have hlaw := Lib.Lanes.evalWith_mapM_of_pi (fun q : SamplerRequest => q.sampler.exact)
    (List.finRange n) draw (fun _ => PMF.uniformOfFintype A) (fun i => f (e i))
    (fun i => by rw [List.get_finRange]; exact h (e i))
  rw [PMF.pi_uniformOfFintype] at hlaw
  change ((List.finRange n).mapM draw).exactEval = _ at hlaw
  rw [hlaw]
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv v, _root_.PMF.map_comp]
  apply congrArg (PMF.uniformOfFintype (Fin (List.finRange n).length → A)).map
  funext u
  apply List.ext_getElem
  · simp only [Function.comp_apply, List.length_ofFn, List.length_finRange]
  · intro k h₁ h₂
    simp only [List.getElem_ofFn, Function.comp_apply, v, e, Equiv.piCongrLeft'_apply, finCongr,
      Equiv.coe_fn_symm_mk]
    rfl

private theorem exact_bind {A B : Type} (program : DrawComp A) (next : A → DrawComp B) :
    (program >>= next).exactEval = program.exactEval.bind (fun a => (next a).exactEval) :=
  OracleComp.evalWith_bind ..

private theorem exact_pure {A : Type} (a : A) : (pure a : DrawComp A).exactEval = PMF.pure a :=
  OracleComp.evalWith_pure (fun q : SamplerRequest => q.sampler.exact) a

/-- The exact reduction draws independent lift coins, then independent uniform units. -/
theorem exactEval_drawBitVector (hs : Statements.lem_samplers)
    {π : TransitionParams} (pub : TransitionPublic π) [NeZero (pub.N ^ 2)]
    (hN : IsModulus π.t pub.N) :
    (drawBitVector pub).exactEval =
      (PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)).bind
        (rerandomizedCiphertexts pub) := by
  have hfield := Lib.SecureAlt.exactEval_drawField_eq_uniform hs π.t 3 (by decide)
  have hderived : (drawDerivedBits pub).exactEval =
      (PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)).map
        (fun u => List.ofFn fun i => derivedBit pub i (u i)) := by
    unfold drawDerivedBits
    apply exactEval_finRange
    intro i
    rw [exact_bind]
    simp_rw [exact_pure]
    change ((drawReadCoins π 3).exactEval).map (fun u => derivedBit pub i (readCoinsOf π 3 u)) = _
    exact Lib.Closed.exactEval_derivedBit π pub i hfield
  have hunit := exactEval_finRange (n := 4 * π.t) (fun _ => drawUnit π.t pub.N)
    (fun _ (u : (ZMod (pub.N ^ 2))ˣ) => (u : ZMod (pub.N ^ 2)).val)
    (fun _ => Lib.SecureAlt.exactEval_drawUnit_eq_uniform hs π.t pub.N hN)
  unfold drawBitVector
  simp only [exact_bind, exact_pure, hderived, hunit, PMF.bind_map]
  apply congrArg (PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)).bind
  funext coins
  unfold rerandomizedCiphertexts
  change (PMF.uniformOfFintype (Fin (4 * π.t) → (ZMod (pub.N ^ 2))ˣ)).map _ = _
  apply congrArg (PMF.uniformOfFintype (Fin (4 * π.t) → (ZMod (pub.N ^ 2))ˣ)).map
  funext units i
  have get_ofFn (f : Fin (4 * π.t) → ℕ) (default : ℕ) :
      (List.ofFn f).getD i.val default = f i := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
  dsimp only
  rw [get_ofFn, get_ofFn]

/-- For a fixed closed key, exact simulation is close to the fresh bit-encryption law.
It also contains at least the uniform lower bound times that law on every event. -/
theorem exactEval_drawBitVector_bounds (hs : Statements.lem_samplers)
    (hp : Statements.lem_paillier) (hd : Statements.lem_derived_bits)
    {α θ δ' : ℚ} {lam : ℕ} (htests : SetupTests α θ δ' lam)
    {key : TransitionKey (params α θ δ' lam).toTransitionParams} (hkey : key.IsClosed)
    [NeZero (key.pub.N ^ 2)] :
    let P := params α θ δ' lam
    let ideal := exactBitCiphertexts P.toTransitionParams key.pub.N
    let actual := (drawBitVector key.pub).exactEval
    let error := 8 * (P.t : ℝ) / P.Xi
    CloseTo actual ideal (ENNReal.ofReal error) ∧
    ∀ event, (1 - error) * (ideal.toOuterMeasure event).toReal ≤
      (actual.toOuterMeasure event).toReal := by
  dsimp only
  rw [exactEval_drawBitVector hs _ hkey.1.modulus]
  let π := (params α θ δ' lam).toTransitionParams
  let μ := PMF.uniformOfFintype (Fin (4 * π.t) → ReadCoins π 3)
  let ideal := exactBitCiphertexts π key.pub.N
  let good : Set (Fin (4 * π.t) → ReadCoins π 3) :=
    {coins | ∀ i, IntervalEvent key 3 (derivedBitRead key.pub i (coins i))}
  have hn := interval_failure_le hd htests hkey
  change (μ.toOuterMeasure goodᶜ).toReal ≤
    8 * (π.t : ℝ) / ((params α θ δ' lam).Xi : ℝ) at hn
  have hcond (coins : Fin (4 * π.t) → ReadCoins π 3) (hc : coins ∈ good) :
      rerandomizedCiphertexts key.pub coins = ideal :=
    rerandomizedCiphertexts_eq_of_intervals hp hd htests hkey coins hc
  constructor
  · intro event
    have h := PMF.toOuterMeasure_bind_le_add_of_le μ (rerandomizedCiphertexts key.pub)
      (fun _ => ideal) event event goodᶜ 0 (fun coins _ hc => by
        rw [hcond coins (Set.notMem_compl_iff.mp hc), add_zero])
    rw [PMF.bind_const, add_zero] at h
    refine h.trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top μ goodᶜ)]
    exact ENNReal.ofReal_le_ofReal hn
  · intro event
    apply PMF.toOuterMeasure_bind_ge_mul μ (rerandomizedCiphertexts key.pub) good event
      ENNReal.toReal_nonneg _ (fun coins _ hc => by rw [hcond coins hc])
    have hcompl := congrArg ENNReal.toReal (PMF.toOuterMeasure_add_compl_ennreal μ good)
    rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top μ good)
      (PMF.toOuterMeasure_ne_top μ goodᶜ), ENNReal.toReal_one] at hcompl
    exact (sub_le_sub_left hn 1).trans_eq (eq_sub_of_add_eq hcompl).symm

end LevelledHE.Lib.KDM

end
