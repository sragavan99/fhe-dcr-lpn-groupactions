module

public import LevelledHE.Lib.SESecurity.ChainLayout
public import LevelledHE.Sanity.Levelled
public import LevelledHE.Statements.lem_se_admissible
public import LevelledHE.Statements.lem_se_samplers
public import LevelledHE.Lib.Samplers.Retry

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open Cslib Cslib.Probability SE

private theorem isModulus_of_capped_pair (P : PrimeSampler) {t : ℕ} (ht : 3 ≤ t) {p q : ℕ}
    (hpq : some (p, q) ∈ (ProbComp.eval (SE.drawModulus P t)).support) : IsModulus t (p * q) := by
  simp only [SE.drawModulus, drawPrimePair, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hpq
  obtain ⟨op, hp, oq, hq, hpair⟩ := hpq
  cases op with
  | none => simp [distinctPrimePair] at hpair
  | some a =>
    cases oq with
    | none => simp [distinctPrimePair] at hpair
    | some b =>
      by_cases hab : a = b
      · simp [distinctPrimePair, hab] at hpair
      · obtain ⟨rfl, rfl⟩ : p = a ∧ q = b := by simpa [distinctPrimePair, hab] using hpair
        obtain ⟨ha, hla, hua⟩ := P.validOutputs t ht p hp
        obtain ⟨hb, hlb, hub⟩ := P.validOutputs t ht q hq
        exact ⟨p, q, ha, hb, hab, hla, hua, hlb, hub, rfl⟩

/-- Successful capped setup calls always give an `IsModulus`, even outside the
set where the sampler exposes failure and collision bounds. -/
theorem isModulus_of_capped_setup (P : PrimeSampler) {t N g : ℕ} (ht : 3 ≤ t)
    (h : some (N, g) ∈ (ProbComp.eval (drawModulusAndBase P t)).support) : IsModulus t N := by
  rw [drawModulusAndBase, drawSetup, ProbComp.eval_map, ProbComp.eval_map,
    PMF.mem_support_map_iff] at h
  obtain ⟨o, ho, hg⟩ := h
  rw [PMF.mem_support_map_iff] at ho
  obtain ⟨os, hos, ho⟩ := ho
  rw [drawSetupSample, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hos
  obtain ⟨opq, hpq, hos⟩ := hos
  cases opq with
  | none =>
    simp only [drawSetupSampleAt, SE.DrawComp.run, cappedRun, OracleComp.interpret_pure,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hos
    cases hos
    cases ho
    cases hg
  | some pq =>
    rcases pq with ⟨p, q⟩
    let seedRequest : SE.DrawComp (Option ℕ) := OracleComp.query (SE.SamplerRequest.unit t (p * q))
    change os ∈ (ProbComp.eval (((fun seed => some (p * q, seed)) <$> seedRequest : SE.DrawComp _).run)).support at hos
    rw [SE.DrawComp.run, Lib.Samplers.eval_cappedRun, OracleComp.evalWith_map,
      PMF.mem_support_map_iff] at hos
    obtain ⟨seed, -, rfl⟩ := hos
    cases ho
    obtain ⟨rfl, rfl⟩ : p * q = N ∧ baseFromSeed (p * q) (seed.getD 1) = g := by simpa using hg
    exact isModulus_of_capped_pair P ht hpq

theorem capped_setup_base_lt (P : PrimeSampler) {t N g : ℕ} (ht : 3 ≤ t)
    (h : some (N, g) ∈ (ProbComp.eval (drawModulusAndBase P t)).support) : g < N ^ 2 := by
  have hmod := isModulus_of_capped_setup P ht h
  obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := hmod
  have : NeZero ((p * q) ^ 2) :=
    ⟨pow_ne_zero _ (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)⟩
  rw [drawModulusAndBase, ProbComp.eval_map, PMF.mem_support_map_iff] at h
  obtain ⟨o, -, ho⟩ := h
  cases o with
  | none => cases ho
  | some pair =>
    rcases pair with ⟨N, gamma⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ho
    obtain ⟨hN, hg⟩ := ho
    subst N
    rw [← hg]
    exact ZMod.val_lt _

private theorem modulusLaw_support_subset (P : PrimeSampler) {t : ℕ} {p q : ℕ}
    (h : some (p, q) ∈ (P.modulusLaw t).support) :
    some (p, q) ∈ (ProbComp.eval (SE.drawModulus P t)).support := by
  unfold PrimeSampler.modulusLaw OracleComp.totalConditionedSome at h
  split at h
  · rw [OracleComp.conditionedSome, PMF.support_filter] at h
    exact h.2
  · simp at h

/-- Outside the sampler's domain the exact setup law can have a placeholder.
On the domain the underlying prime pair has two distinct successful draws. -/
theorem isModulus_of_exact_setup (hSamplers : LevelledHE.Statements.lem_se_samplers)
    (P : PrimeSampler) {t N gamma : ℕ} (ht : 64 ≤ t) (htP : t ∈ P.lengths)
    (h : (N, gamma) ∈ (exactSetupLaw P t).support) : IsModulus t N := by
  rw [exactSetupLaw, PMF.mem_support_bind_iff] at h
  obtain ⟨opq, hpq, hh⟩ := h
  cases opq with
  | none =>
    exact False.elim ((hpq) ((hSamplers.1 P t ht htP).2.2.2.1))
  | some pq =>
    rcases pq with ⟨p, q⟩
    have hm := isModulus_of_capped_pair P (by omega) (modulusLaw_support_subset P hpq)
    have hpos : 0 < p * q := by
      obtain ⟨a, b, ha, hb, -, -, -, -, -, hab⟩ := hm
      rw [hab]
      exact Nat.mul_pos ha.pos hb.pos
    simp only [dite_eq_left hpos, PMF.mem_support_map_iff] at hh
    obtain ⟨_, -, he⟩ := hh
    have heN : p * q = N := congrArg Prod.fst he
    rwa [heN] at hm

theorem pos_of_isModulus {t N : ℕ} (h : IsModulus t N) : 0 < N := by
  obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := h
  exact Nat.mul_pos hp.pos hq.pos

theorem one_lt_of_isModulus {t N : ℕ} (h : IsModulus t N) : 1 < N := by
  obtain ⟨p, q, hp, hq, -, -, -, -, -, rfl⟩ := h
  have hp' := hp.two_le
  have hq' := hq.two_le
  nlinarith

theorem keyModulus_of_tests (hAdmissible : LevelledHE.Statements.lem_se_admissible)
    {lam N : ℕ} (h : SE.SetupTests lam) (hN : IsModulus (SE.params lam).t N) :
    IsKeyModulus (SE.params lam).toTransitionParams N := by
  have hlam : 1 ≤ lam := by
    by_contra! hn
    have he : lam = 0 := by omega
    subst lam
    have bad : ¬ 64 ≤ (SE.params 0).t := by decide
    exact bad h.t_ge
  exact ((hAdmissible lam hlam).2.2 h).2.2.2.1 _ hN

/-- The ordinary public-key framing round-trips each canonical residue. -/
theorem readPublicKey_publicKeyWord {π : SE.TransitionParams} {N g h : ℕ}
    (hN : IsKeyModulus π N) (hg : g < N ^ 2) (hh : h < N ^ 2) :
    readPublicKey π (publicKeyWord π.t ⟨N, g, h⟩) = some ⟨N, g, h⟩ := by
  have hNw : N < 2 ^ (4 * π.t) := by
    apply hN.2.2.1.trans_le
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hN2w : N ^ 2 < 2 ^ (4 * π.t) := by
    calc
      N ^ 2 < (2 ^ (2 * π.t)) ^ 2 := Nat.pow_lt_pow_left hN.2.2.1 (by decide)
      _ = 2 ^ (4 * π.t) := by rw [← pow_mul]; congr 1; omega
  let width := 4 * π.t
  let field := writeBits width
  have hlen (x : ℕ) : (field x).length = width := Sanity.Levelled.length_writeBits _ _
  have header :
      ordinaryKeyHeader (1 + 3 * width) (true :: (field N ++ field g ++ field h)) = true := by
    simp only [ordinaryKeyHeader, List.headD_cons, Bool.true_and, beq_iff_eq, List.length_take,
      List.length_cons, List.length_append, hlen]
    omega
  have hparse (x : ℕ) (tail : List Bool) (hx : x < 2 ^ width) :
      natOfBits ((field x ++ tail).take width) = x := by
    rw [← hlen x, List.take_left]
    exact Sanity.Levelled.natOfBits_writeBits hx
  change (if ordinaryKeyHeader (1 + 3 * width) (true :: (field N ++ field g ++ field h)) then
     let fields := (true :: (field N ++ field g ++ field h)).drop 1
     let N := natOfBits (fields.take width)
     if IsKeyModulus π N then
      some (PublicData.mk N (natOfBits ((fields.drop width).take width) % N ^ 2)
        (natOfBits ((fields.drop (2 * width)).take width) % N ^ 2))
     else none else none) = _
  have hd1 : (field N ++ field g ++ field h).drop width = field g ++ field h := by
    rw [List.append_assoc, List.drop_left' (hlen N)]
  have hd2 : (field N ++ field g ++ field h).drop (2 * width) = field h := by
    apply List.drop_left'
    simp only [List.length_append, hlen]
    omega
  rw [ite_eq_left header]
  simp only [List.drop_succ_cons, List.drop_zero, List.append_assoc,
    hparse N _ hNw, ite_eq_left hN]
  rw [← List.append_assoc, hd1, hd2, hparse g _ (hg.trans hN2w),
    (List.take_eq_self_iff _).mpr (hlen h).le, Sanity.Levelled.natOfBits_writeBits (hh.trans hN2w),
    Nat.mod_eq_of_lt hg, Nat.mod_eq_of_lt hh]

end LevelledHE.Lib.SESecurity

end
