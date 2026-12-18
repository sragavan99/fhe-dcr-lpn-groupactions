module

public import LevelledHE.Lib.SEClosed.LaneTime
public import LevelledHE.Lib.SEClosed.InputBundleTime
import LevelledHE.Lib.SEClosed.Codecs
import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Lib.SEInfraAlt.ReadTiming
import LevelledHE.Lib.SECircuit.EncTime
import LevelledHE.Sanity.Chain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Lib.SECircuit Lib.SEInfraAlt
open Cslib.Encoding (length_encProd)

abbrev BundleArgs := ℕ × LaneArgs
abbrev encBundleArgs : BundleArgs ↪ List Bool := encProd encUnary encLaneArgs

private def boundedLanePair (lam : ℕ) (c : SE.Pair) : SE.Pair :=
  let modulus := 2 ^ (4 * (SE.params lam).t)
  (c.1 % modulus, c.2 % modulus)

private theorem boundedLanePair_polyTime :
    ComputableInPolyTime (fun a : ℕ × SE.Pair => boundedLanePair a.1 a.2)
      (encProd encUnary SE.encSEPair) SE.encSEPair := by
  have hm := binary_two_pow.comp (width4_at_lambda.comp (fst encUnary SE.encSEPair))
  have hc := snd encUnary SE.encSEPair
  exact (binary_mod' hc.fst' hm).prod (binary_mod' hc.snd' hm)

private noncomputable def bundleLane (lane : SE.LaneInput → ProbComp SE.Pair) (a : BundleArgs) :
    ProbComp SE.Pair :=
  boundedLanePair a.2.1 <$> lane (closedLaneInput a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)

/-- Run the same lane program independently for each lane of this bundle. Clips on unsupported
machine inputs give a uniform output-size bound. They are identities on parsed invocation support. -/
@[no_expose] noncomputable def closedBundleProgram (lane : SE.LaneInput → ProbComp SE.Pair)
    (a : BundleArgs) : ProbComp (List SE.Pair) :=
  (List.range a.1).mapM fun _ => bundleLane lane a

attribute [local irreducible] boundedLanePair closedLaneInput in
theorem closedBundleProgram_ppt {lane : SE.LaneInput → ProbComp SE.Pair}
    (hlane : IsPPTOn SE.encSELaneInput SE.encSEPair lane) :
    IsPPTOn encBundleArgs encBundle (closedBundleProgram lane) := by
  let h := id' (encIn := encBundleArgs)
  have harg : ComputableInPolyTime (fun a : BundleArgs =>
      closedLaneInput a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) encBundleArgs SE.encSELaneInput :=
    closedLaneInput_polyTime.comp h.snd'
  have hcap : ComputableInPolyTime (fun a : BundleArgs × SE.Pair => boundedLanePair a.1.2.1 a.2)
      (encProd encBundleArgs SE.encSEPair) SE.encSEPair := by
    have u := fst encBundleArgs SE.encSEPair
    have c := snd encBundleArgs SE.encSEPair
    exact boundedLanePair_polyTime.comp (u.snd'.fst'.prod c)
  have hdraw : IsPPTOn encBundleArgs SE.encSEPair (bundleLane lane) := by
    have hraw := hlane.preprocess harg
    unfold bundleLane
    exact IsPPTOn.map_with (f := fun a c => boundedLanePair a.2.1 c) hraw hcap
  have hconst : IsPPTOn (encProd encBundleArgs encUnary) SE.encSEPair
      (fun a => bundleLane lane a.1) := hdraw.preprocess (fst encBundleArgs encUnary)
  exact IsPPTOn.mapMWith (program := fun a _ => bundleLane lane a) (element := encUnary)
    hconst (range.comp h.fst')

/-- The returned list has the requested length and bounded-size pair fields on every machine input. -/
theorem closedBundleProgram_support {lane : SE.LaneInput → ProbComp SE.Pair} {a : BundleArgs}
    {B : List SE.Pair} (hB : B ∈ (closedBundleProgram lane a).eval.support) :
    B.length = a.1 ∧ ∀ c ∈ B, c.1 < 2 ^ (4 * (SE.params a.2.1).t) ∧
      c.2 < 2 ^ (4 * (SE.params a.2.1).t) := by
  rw [closedBundleProgram, ProbComp.mem_support_mapM_iff] at hB
  refine ⟨hB.length_eq.symm.trans List.length_range, ?_⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hcs := Sanity.Chain.forall₂_getElem hB i (hB.length_eq.symm ▸ hi) hi
  rw [bundleLane, ProbComp.eval_map, PMF.mem_support_map_iff] at hcs
  obtain ⟨z, _, hz⟩ := hcs
  rw [← hz]
  exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem mapM_law {α β : Type} (f g : α → ProbComp β) (h : ∀ a, (f a).eval = (g a).eval)
    (l : List α) : (l.mapM f).eval = (l.mapM g).eval := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, ProbComp.eval_bind, h a, ih]

/-- On the invocation support, the capped program samples exactly the closed gate's lanes. -/
theorem closedBundleProgram_law {lane : SE.LaneInput → ProbComp SE.Pair}
    (hLane : ∀ a ∈ SE.LaneInvocationSupported, (lane a).eval = (SE.laneComputation a).eval)
    {count lam : ℕ} {d : SE.TransitionData} {nand : Bool} {operands : List (List SE.Pair)}
    (hargs : closedLaneInput lam d nand operands ∈ SE.LaneInvocationSupported) :
    (closedBundleProgram lane (count, lam, d, nand, operands)).eval =
      (SE.closedGateBundle (SE.params lam) (d.toPublic (SE.params lam).toTransitionParams)
        (SE.derivedInputs (d.toPublic (SE.params lam).toTransitionParams))
        (if nand then .nand else .ident) operands count).run.eval := by
  have ht : SE.SetupTests lam := hargs.1
  have hN : SE.IsKeyModulus (SE.params lam).toTransitionParams d.N := hargs.2.1
  rw [closedBundleProgram, SE.closedGateBundle, seDrawRun_mapM]
  apply mapM_law
  intro i
  rw [bundleLane, ProbComp.eval_map, hLane _ hargs, closedLaneInput_law]
  refine (PMF.map_congr_on_support _ _ id (fun c hc => ?_)).trans (PMF.map_id _)
  obtain ⟨hl, hr⟩ := closedLane_range ht d hN _ _ hc
  exact Prod.ext (Nat.mod_eq_of_lt (hl.trans (pair_field_bound hN)))
    (Nat.mod_eq_of_lt (hr.trans (pair_field_bound hN)))

/-- Size of the encoded output bundle, including its list framing. -/
theorem closedBundleProgram_length_le {lane : SE.LaneInput → ProbComp SE.Pair}
    {a : BundleArgs} {B : List SE.Pair} (hB : B ∈ (closedBundleProgram lane a).eval.support) :
    (encBundle B).length ≤ a.1 * (24 * (SE.params a.2.1).t + 3) := by
  obtain ⟨hlen, hrange⟩ := closedBundleProgram_support hB
  have hsize : ∀ c ∈ B, (SE.encSEPair c).length ≤ 12 * (SE.params a.2.1).t + 1 := by
    intro c hc
    obtain ⟨h₁, h₂⟩ := hrange c hc
    have s₁ := Nat.size_le.mpr h₁
    have s₂ := Nat.size_le.mpr h₂
    change (encProd encNat encNat c).length ≤ _
    rw [length_encProd, length_encNat_eq_size, length_encNat_eq_size]
    omega
  have h := length_encList_le SE.encSEPair B hsize
  rw [hlen] at h
  exact h.trans (Nat.mul_le_mul_left _ (by omega))

end LevelledHE.Lib.SEClosed

end
