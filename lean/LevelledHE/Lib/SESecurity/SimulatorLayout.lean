module

public import LevelledHE.Lib.SESecurity.ViewShape
import CslibFrontier.Foundations.Data.List.Counting

@[expose] public section

namespace LevelledHE.Lib.SESecurity

open SE

private theorem flatten_table_rows (J n : ℕ) (xs : List Pair)
    (hLen : xs.length = n * J) :
    ((List.range n).map fun k => (xs.drop (k * J)).take J).flatten = xs := by
  induction n generalizing xs with
  | zero => simpa using (List.length_eq_zero_iff.mp (by simpa using hLen)).symm
  | succ n ih =>
    have hDrop : (xs.drop J).length = n * J := by
      simp only [List.length_drop, hLen, Nat.succ_mul, Nat.add_sub_cancel]
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map,
      Nat.zero_mul, List.drop_zero]
    have hNested : ((fun k => (xs.drop (k * J)).take J) ∘ Nat.succ) =
        (fun k => ((xs.drop J).drop (k * J)).take J) := by
      funext k
      rw [Function.comp_apply, List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [hNested, ih (xs.drop J) hDrop, List.take_append_drop]

/-- A convenient serialization of the simulator's outputs. The data after the
depth header and the common residues is emitted directly in table order. -/
def linearChainWord (p : SE.SchemeParams) (L N g : ℕ) (powers : List ℕ) (pairs : List Pair) :
    List Bool :=
  publicKeyWord p.t ⟨N, g, powers.headD 0⟩ ++
    ([true] ++ List.replicate L true ++ [false]) ++
    (writeBits (4 * p.t) N ++ writeBits (4 * p.t) g) ++
    powers.flatMap (writeBits (4 * p.t)) ++ pairs.tail.flatMap (pairWord p.t) ++
    pairWord p.t (pairs.headD (0, 0))

theorem linearChainWord_length (p : SE.SchemeParams) (L N g : ℕ) (powers : List ℕ)
    (pairs : List Pair) (hp : powers.length = p.M L) (hq : pairs.length = p.U L) :
    (linearChainWord p L N g powers pairs).length = levelledViewWidth p L := by
  have hp' : (powers.flatMap (writeBits (4 * p.t))).length = p.M L * (4 * p.t) := by
    rw [List.length_flatMap_of_forall_length_eq (fun _ _ => Sanity.Levelled.length_writeBits _ _), hp]
  have hq' : (pairs.tail.flatMap (pairWord p.t)).length = (p.M L - 1) * p.J * (8 * p.t) := by
    rw [List.length_flatMap_of_forall_length_eq (fun _ _ => SECycle.length_pairWord _ _),
      List.length_tail, hq, SE.SchemeParams.U, Nat.add_comm 1, Nat.add_sub_cancel]
  simp only [linearChainWord, publicKeyWord, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, Sanity.Levelled.length_writeBits,
    SECycle.length_publicResiduesWord, SECycle.length_pairWord, hp', hq', levelledViewWidth,
    evalKeyWidth]
  simp only [Nat.mul_comm (p.M L) (4 * p.t), Nat.mul_comm ((p.M L - 1) * p.J) (8 * p.t),
    Nat.mul_assoc (8 * p.t)]
  omega

theorem encLevelledView_assembleChainView_eq_linear (p : SE.SchemeParams) (L N g : ℕ)
    (powers : List ℕ) (pairs : List Pair) (hp : powers.length = p.M L) (hq : pairs.length = p.U L) :
    encLevelledView (levelledViewWidth p L) (assembleChainView p L N g powers pairs) =
      linearChainWord p L N g powers pairs := by
  have hTail : pairs.tail.length = (p.M L - 1) * p.J := by
    rw [List.length_tail, hq, SE.SchemeParams.U, Nat.add_comm 1, Nat.add_sub_cancel]
  have hRows :
      ((List.range (p.M L - 1)).map fun k => (pairs.drop (1 + k * p.J)).take p.J).flatten = pairs.tail := by
    simpa only [← List.drop_drop, List.drop_one] using
      flatten_table_rows p.J (p.M L - 1) pairs.tail hTail
  have hRaw :
      let v := assembleChainView p L N g powers pairs
      v.1 ++ v.2.1 ++ v.2.2 = linearChainWord p L N g powers pairs := by
    simp only [assembleChainView, evalKeyWord, linearChainWord, hRows, List.append_assoc]
  rw [encLevelledView, hRaw]
  simp only [linearChainWord_length _ _ _ _ _ _ hp hq, Nat.sub_self, List.replicate_zero, List.append_nil]

end LevelledHE.Lib.SESecurity

end
