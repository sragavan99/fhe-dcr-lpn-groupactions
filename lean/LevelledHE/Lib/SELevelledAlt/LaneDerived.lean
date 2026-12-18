module

public import LevelledHE.Lib.SELevelledAlt.LaneInput
import LevelledHE.Lib.EfficiencyAlt.ReadMachineSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Foundations.Data.List.IdxOf

@[expose] public section

namespace LevelledHE.Lib.SELevelledAlt

open Cslib Cslib.Encoding Polynomial Turing.MultiTapeTM ComputableInPolyTime
open SEInfraAlt (readParamsEll_unary seDictionaryMasks seDictionaryMasks_polyTime)

/-- Compute the derived pairs from the first table of a lane block. The row
indices use the same dictionary order as the slot coefficients. -/
def laneDerivedInputs (a : SE.LaneInput) : List SE.Pair :=
  SE.derivedInputs (SE.laneTables (SE.params a.lam) a.N a.tables).1

theorem laneDerivedInputs_range {a : SE.LaneInput} (hN : 0 < a.N) {c : SE.Pair}
    (hc : c ∈ laneDerivedInputs a) : SE.PairInRange a.N c := by
  unfold laneDerivedInputs SE.derivedInputs at hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
  let : NeZero ((SE.laneTables (SE.params a.lam) a.N a.tables).1.N ^ 2) := ⟨pow_ne_zero _ hN.ne'⟩
  exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩

private abbrev KernelInput := SE.LaneInput × ℕ

private abbrev encKernelInput : KernelInput ↪ List Bool := encProd SE.encSELaneInput encUnary

private def derivedKernel (a : KernelInput) : List SE.Pair :=
  let masks := seDictionaryMasks a.1.lam a.2
  let rows := a.1.tables.getD 0 []
  let N := a.1.N
  (List.range (SE.params a.1.lam).ell).map fun i =>
    let c := rows.getD (masks.idxOf (2 ^ i)) (1, 1)
    (powMod (N ^ 2) c.1 (N / 2), powMod (N ^ 2) c.2 (N / 2))

private theorem derivedKernel_polyTime :
    ComputableInPolyTime derivedKernel encKernelInput (encList SE.encSEPair) := by
  have ha := fst SE.encSELaneInput encUnary
  have hlam := SE.encSELaneInput_lam_polyTime ha
  have he := readParamsEll_unary.comp hlam
  have hi := id' (encIn := encProd encKernelInput encUnary)
  have hN := SE.encSELaneInput_N_polyTime hi.fst'.fst'
  have htables := SE.encSELaneInput_tables_polyTime hi.fst'.fst'
  have hrows := listGetDWithInput htables (const 0) []
  have hmasks := seDictionaryMasks_polyTime.comp ((hlam.comp hi.fst').prod hi.fst'.snd')
  have hidx := (idxOf encNat).comp (hmasks.prod (binary_two_pow.comp hi.snd'))
  have hc := listGetDWithInput hrows hidx (1, 1)
  have hm := binary_mul' hN hN
  have hpow := binary_div' hN (const 2)
  refine (mapWithInput (f := fun a i =>
    let c := (a.1.tables.getD 0 []).getD ((seDictionaryMasks a.1.lam a.2).idxOf (2 ^ i)) (1, 1)
    (powMod (a.1.N * a.1.N) c.1 (a.1.N / 2),
      powMod (a.1.N * a.1.N) c.2 (a.1.N / 2))) (range.comp he)
    ((computableInPolyTime_powMod hm hc.fst' hpow).prod
      (computableInPolyTime_powMod hm hc.snd' hpow))).of_enc_eq fun a => ?_
  simp only [derivedKernel, Function.comp_apply, pow_two]

private theorem mask_injective (π : SE.TransitionParams) :
    Function.Injective (G.monomialMask (b := π.ell)) := by
  intro I J h
  ext i
  have hi := congrArg (fun z : ℕ => z.testBit i.val) h
  simpa only [SEInfraAlt.seMonomialMask_testBit, indicatorPoint, decide_eq_decide] using hi

private theorem pairPow_half_eq (N : ℕ) (c : SE.Pair) :
    SE.pairPow N (SE.canonicalPair N c) ((N / 2 : ℕ) : ℤ) =
      (powMod (N ^ 2) c.1 (N / 2), powMod (N ^ 2) c.2 (N / 2)) := by
  by_cases hN : N = 0
  · subst N
    rfl
  · have hm : N ^ 2 ≠ 0 := pow_ne_zero _ hN
    simp only [SE.pairPow, SE.residuePow, SE.canonicalPair, ← Nat.cast_pow, ZMod.val_natCast,
      powMod_of_ne_zero hm]
    exact Prod.ext (Nat.pow_mod _ _ _).symm (Nat.pow_mod _ _ _).symm

private theorem derivedKernel_eq (a : SE.LaneInput) :
    derivedKernel (a, (SE.params a.lam).J) = laneDerivedInputs a := by
  let π := (SE.params a.lam).toTransitionParams
  unfold derivedKernel laneDerivedInputs SE.derivedInputs
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
    rfl
  · intro i hi hj
    have hj' : i < π.ell := by simpa only [List.length_ofFn] using hj
    let I : Finset (SE.Var π) := {⟨i, hj'⟩}
    have hs : G.monomialMask I = 2 ^ i := by simp [G.monomialMask, I]
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, SE.derivedBit,
      SE.laneTables, SE.TransitionData.toPublic]
    rw [SEInfraAlt.seDictionaryMasks_eq a.lam _ le_rfl, ← hs,
      List.idxOf_map_of_injective (mask_injective π)]
    exact (pairPow_half_eq _ _).symm

/-- Generate the initial derived inputs with a unary dictionary budget. The
budget is taken from the binary parameter table, as in Part I's derived-input
machine. The clock only charges the polynomial dictionary bound on support. -/
theorem laneDerivedInputs_timed :
    ∃ q : Polynomial ℕ, DetTimedOn SE.encSELaneInput (encList SE.encSEPair) laneDerivedInputs
      (fun _ : Unit => SE.LaneInvocationSupported)
      (fun _ a => q.eval (a.lam + (SE.encPairLists a.operands).length)) := by
  obtain ⟨p, hp⟩ := laneInput_length_le
  refine EfficiencyAlt.detTimedOn_with_unary_budget
    (fun a => a.lam + (SE.encPairLists a.operands).length)
    (SEInfraAlt.seParamsJ_binary.comp (SE.encSELaneInput_lam_polyTime id'))
    derivedKernel_polyTime [] derivedKernel_eq (p + 2 * (X + 2)) ?_
  intro _ a ha
  have hin := hp a ha
  have hb := SEInfraAlt.seDictionaryBudget_le ha.1
  simp only [Function.comp_apply, eval_add, eval_mul, eval_ofNat, eval_X]
  omega

end LevelledHE.Lib.SELevelledAlt

end
