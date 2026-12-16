module

public import LevelledHE.Lib.AmpSize.Indices
public import CslibFrontier.Languages.Probabilistic.Iteration
import LevelledHE.Lib.AmpSizeAlt.DrawTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Probabilistic.Adaptive
import CslibFrontier.Probability.PMF.Map

/-! The ordered distinct-index sampler runs with binary interval bounds and a unary count. -/

public section

namespace LevelledHE.Lib.AmpSizeAlt

open Cslib Cslib.Probability LevelledHE.Lib.AmpSize Turing.MultiTapeTM
open ComputableInPolyTime

private abbrev EmbeddingInput := ℕ × ℕ × ℕ
private abbrev encEmbeddingInput : EmbeddingInput ↪ List Bool :=
  encProd encUnary (encProd encUnary encNat)

private abbrev EmbeddingState := ℕ × List ℕ
private abbrev encEmbeddingState : EmbeddingState ↪ List Bool :=
  encProd encNat (encList encNat)

private def embeddingCount (a : EmbeddingInput) : ℕ :=
  if a.2.1 ≤ a.2.2 then a.2.1 else 0

private def skipIndex (head index : ℕ) : ℕ :=
  if index < head then index else index + 1

private def growEmbedding (head : ℕ) (indices : List ℕ) : List ℕ :=
  head :: indices.map (skipIndex head)

private noncomputable def embeddingStep (attempts : ℕ) (s : EmbeddingState) :
    ProbComp EmbeddingState :=
  (fun head => (s.1 + 1, growEmbedding head s.2)) <$> cappedIndex (s.1 + 1) attempts

/-- Draw an ordered list of distinct indices from `[0, m)` using capped interval draws.
The loop builds the tail first and reindexes it at each insertion. It returns the empty list if
the requested dimension exceeds the population. -/
noncomputable def cappedEmbeddingWords (attempts d m : ℕ) : ProbComp (List ℕ) :=
  Prod.snd <$> OracleComp.iterate (embeddingCount (attempts, d, m))
    (embeddingStep attempts) (m - d, [])

private theorem embeddingStep_ppt :
    IsPPTOn (encProd encEmbeddingInput encEmbeddingState) encEmbeddingState
      (fun a => embeddingStep a.1.1 a.2) := by
  let encIn := encProd encEmbeddingInput encEmbeddingState
  have hn := binary_add' (snd encEmbeddingInput encEmbeddingState).fst' (const 1)
  have hattempts := (fst encEmbeddingInput encEmbeddingState).fst'
  have hdraw := isPPTOn_cappedIndex hn hattempts
  have hskip : ComputableInPolyTime (fun a : ℕ × ℕ => skipIndex a.1 a.2)
      (encProd encNat encNat) encNat := by
    have hhead := fst encNat encNat
    have hi := snd encNat encNat
    refine (ite' (binary_lt' hi hhead) hi (binary_add' hi (const 1))).of_enc_eq fun a => ?_
    simp only [skipIndex, decide_eq_true_eq]
  have hs := fst encIn encNat
  have hhead := snd encIn encNat
  have htail := (snd encEmbeddingInput encEmbeddingState).snd'.comp hs
  have hlifted := mapWith hskip hhead htail
  have hpost : ComputableInPolyTime
      (fun a : (EmbeddingInput × EmbeddingState) × ℕ =>
        (a.1.2.1 + 1, growEmbedding a.2 a.1.2.2))
      (encProd encIn encNat) encEmbeddingState :=
    (hn.comp hs).prod ((cons encNat).comp (hhead.prod hlifted))
  exact hdraw.map_with (f := fun a head => (a.2.1 + 1, growEmbedding head a.2.2)) hpost

private def EmbeddingBound (a : EmbeddingInput) (i : ℕ) (s : EmbeddingState) : Prop :=
  s.1 = a.2.2 - a.2.1 + i ∧ s.2.length = i ∧ ∀ j ∈ s.2, j < s.1

private theorem embeddingBound_step (a : EmbeddingInput) (i : ℕ) (s : EmbeddingState)
    (hs : EmbeddingBound a i s) :
    ∀ next ∈ (embeddingStep a.1 s).eval.support, EmbeddingBound a (i + 1) next := by
  intro next hnext
  rw [embeddingStep, ProbComp.eval_map, PMF.mem_support_map_iff] at hnext
  obtain ⟨head, hhead, rfl⟩ := hnext
  have hlt := mem_support_cappedIndex_lt (by omega : 0 < s.1 + 1) hhead
  refine ⟨by rw [hs.1, Nat.add_assoc], by simp [growEmbedding, hs.2.1], ?_⟩
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact hlt
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hj
    have h := hs.2.2 k hk
    unfold skipIndex
    split <;> omega

private theorem embeddingBound_length (a : EmbeddingInput) (i : ℕ) (s : EmbeddingState)
    (hi : i ≤ embeddingCount a) (hs : EmbeddingBound a i s) :
    (encEmbeddingState s).length ≤ 4 * ((encEmbeddingInput a).length + 1) ^ 2 := by
  have hib : i ≤ a.2.1 ∧ s.1 ≤ a.2.2 := by
    by_cases h : a.2.1 ≤ a.2.2
    · simp only [embeddingCount, ite_eq_left h] at hi
      exact ⟨hi, by rw [hs.1]; omega⟩
    · simp only [embeddingCount, ite_eq_right h] at hi
      exact ⟨by omega, by rw [hs.1]; omega⟩
  let L := (encEmbeddingInput a).length
  have hL : a.2.1 ≤ L ∧ (encNat a.2.2).length ≤ L := by
    simp only [L, length_encProd, encUnary_apply, List.length_replicate]
    omega
  have hsize {x : ℕ} (hx : x ≤ a.2.2) : (encNat x).length ≤ L :=
    (length_encNat_mono hx).trans hL.2
  have hlist := length_encList_le encNat s.2 fun j hj => hsize ((hs.2.2 j hj).le.trans hib.2)
  have hslen := hsize hib.2
  rw [hs.2.1] at hlist
  have hstate : (encEmbeddingState s).length = 2 * (encNat s.1).length + 1 + (encList encNat s.2).length :=
    length_encProd _ _ _
  rw [hstate]
  calc
    _ ≤ 2 * L + 1 + L * (2 * L + 1) :=
      Nat.add_le_add (by omega) (hlist.trans (Nat.mul_le_mul_right _ (hib.1.trans hL.1)))
    _ ≤ 4 * (L + 1)^2 := by nlinarith

/-- The sampler's clock is polynomial in the unary attempt and dimension fields and the binary
encoding of the population size. -/
theorem isPPTOn_cappedEmbeddingWords :
    IsPPTOn (encProd encUnary (encProd encUnary encNat)) (encList encNat)
      (fun a => cappedEmbeddingWords a.1 a.2.1 a.2.2) := by
  have hd := (snd encUnary (encProd encUnary encNat)).fst'
  have hm := (snd encUnary (encProd encUnary encNat)).snd'
  have hdb := unary_to_binary.comp hd
  have hcount : ComputableInPolyTime embeddingCount encEmbeddingInput encUnary := by
    refine (ite' (binary_le' hdb hm) hd (const 0)).of_enc_eq fun a => ?_
    simp only [embeddingCount, Function.comp_apply, decide_eq_true_eq]
  have hinit : ComputableInPolyTime (fun a : EmbeddingInput => (a.2.2 - a.2.1, []))
      encEmbeddingInput encEmbeddingState :=
    (binary_sub' hm hdb).prod (const [])
  have hloop := (IsPPTOn.iterateWith_spec hcount hinit embeddingStep_ppt EmbeddingBound
    (fun _ => ⟨by simp, rfl, by simp⟩)
    (fun a i s _ hs => embeddingBound_step a i s hs)
    (size := fun a => 4 * ((encEmbeddingInput a).length + 1) ^ 2)
    ⟨fun L => 4 * (L + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    embeddingBound_length).1
  exact (hloop.map (snd encNat (encList encNat))).congr fun ⟨_, _, _⟩ => rfl

private def embeddingWords {d m : ℕ} (idx : Fin d ↪ Fin m) : List ℕ :=
  List.ofFn fun i => (idx i).val

private theorem embeddingWords_cons {d m : ℕ} (head : Fin (m + 1)) (tail : Fin d ↪ Fin m) :
    embeddingWords (embeddingConsEquiv d m (head, tail)) =
      growEmbedding head.val (embeddingWords tail) := by
  rw [embeddingWords, List.ofFn_succ, growEmbedding, embeddingWords, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  change (head.succAbove (tail i)).val = skipIndex head.val (tail i).val
  by_cases h : (tail i).val < head.val
  · rw [skipIndex, ite_eq_left h, Fin.succAbove_of_castSucc_lt _ _ h]
    rfl
  · rw [skipIndex, ite_eq_right h, Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt h)]
    rfl

private theorem eval_cappedFin_val (bound attempts : ℕ) [NeZero bound] :
    (cappedFin bound attempts).eval.map Fin.val = (cappedIndex bound attempts).eval := by
  rw [cappedFin, ProbComp.eval_map, PMF.map_comp]
  refine (PMF.map_congr_on_support _ _ id fun x hx => ?_).trans (PMF.map_id _)
  change x % bound = x
  exact Nat.mod_eq_of_lt (mem_support_cappedIndex_lt (NeZero.pos bound) hx)

private theorem eval_embeddingStep (attempts d m : ℕ) (h : d ≤ m) :
    ((cappedEmbedding attempts d m h).eval.map (fun tail => (m, embeddingWords tail))).bind
        (fun s => (embeddingStep attempts s).eval) =
      (cappedEmbedding attempts (d + 1) (m + 1) (Nat.succ_le_succ h)).eval.map
        (fun idx => (m + 1, embeddingWords idx)) := by
  conv_rhs => rw [cappedEmbedding, ProbComp.eval_bind, PMF.map_bind]
  simp only [PMF.bind_map, Function.comp_def, embeddingStep, ProbComp.eval_map, PMF.map_comp]
  rw [← eval_cappedFin_val (m + 1) attempts]
  simp only [embeddingWords_cons, PMF.map, Function.comp_def]
  rw [PMF.bind_comm, PMF.bind_bind]
  simp only [PMF.pure_bind]

private theorem eval_embeddingLoop (attempts d m : ℕ) (h : d ≤ m) :
    ProbComp.eval (OracleComp.iterate d (embeddingStep attempts) (m - d, [])) =
      (cappedEmbedding attempts d m h).eval.map (fun idx => (m, embeddingWords idx)) := by
  induction d generalizing m with
  | zero =>
    simp only [OracleComp.iterate_zero, cappedEmbedding, ProbComp.eval_pure, PMF.pure_map,
      Nat.sub_zero, embeddingWords, List.ofFn_zero]
  | succ d ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.succ_sub_succ, OracleComp.iterate_succ, ProbComp.eval_bind,
        ih m (Nat.le_of_succ_le_succ h)]
      exact eval_embeddingStep attempts d m (Nat.le_of_succ_le_succ h)

/-- The list implementation has the exact law of the finite embedding, projected in index order. -/
theorem eval_cappedEmbeddingWords (attempts d m : ℕ) (h : d ≤ m) :
    (cappedEmbeddingWords attempts d m).eval =
      ((fun idx => List.ofFn fun i => (idx i).val) <$> cappedEmbedding attempts d m h).eval := by
  have hcount : embeddingCount (attempts, d, m) = d := ite_eq_left h
  rw [cappedEmbeddingWords, hcount, ProbComp.eval_map, eval_embeddingLoop attempts d m h,
    ProbComp.eval_map, PMF.map_comp]
  rfl

end LevelledHE.Lib.AmpSizeAlt

end
