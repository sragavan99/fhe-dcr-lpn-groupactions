module

public import LevelledHE.Lib.DecCircuit.Composition
public import LevelledHE.Lib.DecCircuit.Bounds

/-! The paper's parallel decoder and majority circuits before levelling. -/

@[expose] public section

namespace LevelledHE.Lib.DecCircuit

open Cslib Cslib.Circuits

/-- The common input to the two lane circuit generators. -/
abbrev LaneInput := ℕ × ℕ × List (List ℕ)

/-- A uniform family of the decoder circuits of the paper. -/
abbrev Decoder := (p : ℕ × ℕ × List ℕ) → NandCircuit (4 * p.1) 1

/-- A uniform family that turns a gadget circuit into a circuit with levels. -/
abbrev Levelizer := ℕ × (Σ n, Circuit nandSignature n 1) → LeveledCircuit

/-- The decoder at position `offset + k` in the list of lane operands. -/
def decoderAt (decoder : Decoder) (p : LaneInput) (offset : ℕ) (k : Fin 33) :
    NandCircuit (4 * p.1) 1 :=
  decoder (p.1, p.2.1, p.2.2.getD (offset + k.val) [])

/-- The two constant input wires, in ascending order. -/
def laneConstants (m : ℕ) : Circuit nandSignature (m + 2) 2 :=
  Circuit.wiring nandSignature (Fin.natAdd m)

/-- Run 33 decoders on the same inputs, then take the majority of their outputs.
The majority circuit receives the original two constant wires. -/
def majorityLane (C : NandCircuit 33 1) (decoder : Decoder) (p : LaneInput) (offset : ℕ) :
    NandCircuit (4 * p.1) 1 :=
  C.comp ((Circuit.pi (decoderAt decoder p offset)).append (laneConstants (4 * p.1)))

/-- The two blocks of 33 decoders and their majorities feed a final NAND gate. -/
def nandLane (C : NandCircuit 33 1) (decoder : Decoder) (p : LaneInput) :
    NandCircuit (4 * p.1) 1 :=
  (Circuit.oneGate (σ := nandSignature) .nand (id : Fin 2 → Fin 2)).comp
    ((majorityLane C decoder p 0).append (majorityLane C decoder p 33))

/-- Apply the levelizer at the paper's number of levels to the lane gadget. -/
def levelLane (levelize : Levelizer) (C : (p : LaneInput) → NandCircuit (4 * p.1) 1)
    (p : LaneInput) : LeveledCircuit :=
  levelize (paramΓ p.1, ⟨4 * p.1 + 2, C p⟩)

private theorem majority_lane_eval (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (offset : ℕ) (x : Fin (4 * p.1) → Bool)
    (hC : ∀ y : Fin 33 → Bool, C.eval y 0 = majority 33 y) :
    (majorityLane C decoder p offset).eval x 0 =
      majority 33 fun k => (decoderAt decoder p offset k).eval x 0 := by
  unfold majorityLane NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_append, Circuit.eval_pi]
  have hconst : (laneConstants (4 * p.1)).eval nandInterpretation
      (Fin.append x ![false, true]) = ![false, true] := by
    funext i
    change Fin.append x ![false, true] (Fin.natAdd (4 * p.1) i) = _
    exact Fin.append_right _ _ _
  rw [hconst]
  exact hC _

private theorem majority_lane_depth_le (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (offset depth : ℕ)
    (hC : C.depth ≤ 84) (hD : ∀ k, (decoderAt decoder p offset k).depth ≤ depth) :
    (majorityLane C decoder p offset).depth ≤ depth + 84 := by
  have h := program_depth_pi_le (decoderAt decoder p offset) hD
  have hc : (laneConstants (4 * p.1)).program.depth = 0 := rfl
  have hp := program_depth_parallel_le (Circuit.pi (decoderAt decoder p offset))
    (laneConstants (4 * p.1))
  rw [hc, max_eq_left (Nat.zero_le _)] at hp
  exact (program_depth_comp_le C _).trans ((Nat.add_le_add hC (hp.trans h)).trans_eq
    (Nat.add_comm _ _))

private theorem majority_lane_size_le (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (offset size : ℕ)
    (hC : C.size ≤ 5544) (hD : ∀ k, (decoderAt decoder p offset k).size ≤ size) :
    (majorityLane C decoder p offset).size ≤ 33 * size + 5544 := by
  have h := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hD k)
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at h
  have hc : (laneConstants (4 * p.1)).size = 0 := rfl
  simp only [majorityLane, Circuit.size_comp, Circuit.size_append, Circuit.size_pi, hc, add_zero]
  omega

private theorem nand_lane_eval (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (x : Fin (4 * p.1) → Bool) :
    (nandLane C decoder p).eval x 0 =
      !((majorityLane C decoder p 0).eval x 0 && (majorityLane C decoder p 33).eval x 0) := by
  unfold nandLane NandCircuit.eval
  rw [Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_append, nandInterpretation]
  rfl

private theorem nand_lane_depth_le (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (depth : ℕ) (h₁ : (majorityLane C decoder p 0).depth ≤ depth)
    (h₂ : (majorityLane C decoder p 33).depth ≤ depth) :
    (nandLane C decoder p).depth ≤ depth + 1 := by
  have h := (program_depth_parallel_le (majorityLane C decoder p 0)
    (majorityLane C decoder p 33)).trans (max_le h₁ h₂)
  have hc : (Circuit.oneGate (σ := nandSignature) .nand (id : Fin 2 → Fin 2)).program.depth ≤ 1 :=
    Program.depth_le_gateCount _
  exact (program_depth_comp_le _ _).trans ((Nat.add_le_add hc h).trans_eq (Nat.add_comm _ _))

private theorem nand_lane_size_le (C : NandCircuit 33 1) (decoder : Decoder)
    (p : LaneInput) (size : ℕ) (h₁ : (majorityLane C decoder p 0).size ≤ size)
    (h₂ : (majorityLane C decoder p 33).size ≤ size) :
    (nandLane C decoder p).size ≤ 2 * size + 1 := by
  simp only [nandLane, Circuit.size_comp, Circuit.size_append, Circuit.size_oneGate]
  omega

private theorem dec_list_at {t N : ℕ} {cs : List (List ℕ)}
    (hcs : ∀ c ∈ cs, IsDecList t N c) {i : ℕ} (hi : i < cs.length) :
    IsDecList t N (cs.getD i []) := by
  rw [List.getD_eq_getElem _ _ hi]
  exact hcs _ (List.getElem_mem hi)

/-- The levelizer preserves the function and gives the stated lane size and level bounds. -/
theorem level_lane_spec {levelize : Levelizer}
    (hlev : ∀ D m : ℕ, 2 ≤ D → ∀ C : NandCircuit m 1, C.depth ≤ D - 1 →
      (levelize (D, ⟨m + 2, C⟩)).levels = D ∧
      (levelize (D, ⟨m + 2, C⟩)).inputs = m ∧
      (levelize (D, ⟨m + 2, C⟩)).size ≤ (C.size + m + 2) * D ∧
      (levelize (D, ⟨m + 2, C⟩)).Computes fun x => C.eval (fun i => x.getD i false) 0)
    (C : (p : LaneInput) → NandCircuit (4 * p.1) 1)
    (p : LaneInput) (ht : 64 ≤ p.1) (hd : (C p).depth ≤ paramΓ p.1 - 1)
    (hs : (C p).size ≤ 1200 * p.1 * paramΛ p.1 ^ 3)
    (f : List Bool → Bool) (hf : ∀ x : List Bool, (C p).eval (fun i => x.getD i false) 0 = f x) :
    (levelLane levelize C p).levels = paramΓ p.1 ∧
      (levelLane levelize C p).inputs = 4 * p.1 ∧
      (levelLane levelize C p).size ≤ paramH p.1 ∧
      (levelLane levelize C p).Computes f := by
  obtain ⟨hlevels, hinputs, hsize, hcomputes⟩ := hlev _ _ (two_le_paramΓ ht) (C p) hd
  refine ⟨hlevels, hinputs, hsize.trans ?_, ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.add_le_add_right hs _) _)).trans
      (lane_level_size_bound ht)
  · rwa [show (fun x : List Bool => (C p).eval (fun i => x.getD i false) 0) = f from funext hf]
      at hcomputes

/-- The raw NAND-type gadget has the depth, size and function used by the levelizer. -/
theorem nand_lane_spec {decoder : Decoder} {C : NandCircuit 33 1}
    (hdec : ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : List ℕ, IsDecList t N c →
      (decoder (t, N, c)).depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 ∧
      (decoder (t, N, c)).size ≤ 17 * t * paramΛ t ^ 3 ∧
      ∀ x : Fin (4 * t) → Bool, (decoder (t, N, c)).eval x 0 = dec t N c x)
    (hsize : C.size ≤ 5544) (hdepth : C.depth ≤ 84)
    (hmajority : ∀ x : Fin 33 → Bool, C.eval x 0 = majority 33 x)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N)
    {cs : List (List ℕ)} (hlen : cs.length = 66)
    (hcs : ∀ c ∈ cs, IsDecList t N c) :
    (nandLane C decoder (t, N, cs)).depth ≤ paramΓ t - 1 ∧
    (nandLane C decoder (t, N, cs)).size ≤ 1200 * t * paramΛ t ^ 3 ∧
    ∀ x : List Bool, (nandLane C decoder (t, N, cs)).eval (fun i => x.getD i false) 0 =
      laneNandFn t N cs x := by
  have hg (offset : ℕ) (ho : offset ≤ 33) (k : Fin 33) :=
    hdec t N ht hN _ (dec_list_at hcs (i := offset + k.val) (by have := k.isLt; omega))
  refine ⟨?_, ?_, ?_⟩
  · refine (nand_lane_depth_le C decoder _ _ (majority_lane_depth_le C decoder _ _ _ hdepth
      fun k => (hg 0 (by decide) k).1) (majority_lane_depth_le C decoder _ _ _ hdepth
      fun k => (hg 33 le_rfl k).1)).trans ?_
    simpa only [Nat.add_assoc] using lane_depth_bound ht
  · refine (nand_lane_size_le C decoder _ _ (majority_lane_size_le C decoder _ _ _ hsize
      fun k => (hg 0 (by decide) k).2.1) (majority_lane_size_le C decoder _ _ _ hsize
      fun k => (hg 33 le_rfl k).2.1)).trans ?_
    calc
      _ = 66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 + 1 := by ring
      _ ≤ _ := lane_gadget_size_bound ht
  · intro x
    rw [nand_lane_eval, majority_lane_eval _ _ _ _ _ hmajority,
      majority_lane_eval _ _ _ _ _ hmajority, laneNandFn]
    have hfunc (offset : ℕ) (ho : offset ≤ 33) :
        (fun k : Fin 33 => (decoderAt decoder (t, N, cs) offset k).eval
          (fun i => x.getD i false) 0) = fun k => dec t N (cs.getD (offset + k.val) [])
            (fun i => x.getD i false) := funext fun k => (hg offset ho k).2.2 _
    rw [hfunc 0 (by decide), hfunc 33 le_rfl]
    simp only [Nat.zero_add]

/-- The raw identity-type gadget has the depth, size and function used by the levelizer. -/
theorem ident_lane_spec {decoder : Decoder} {C : NandCircuit 33 1}
    (hdec : ∀ t N : ℕ, 64 ≤ t → IsModulus t N → ∀ c : List ℕ, IsDecList t N c →
      (decoder (t, N, c)).depth ≤ 8 * Nat.clog 2 (64 * (t + 1)) ^ 3 ∧
      (decoder (t, N, c)).size ≤ 17 * t * paramΛ t ^ 3 ∧
      ∀ x : Fin (4 * t) → Bool, (decoder (t, N, c)).eval x 0 = dec t N c x)
    (hsize : C.size ≤ 5544) (hdepth : C.depth ≤ 84)
    (hmajority : ∀ x : Fin 33 → Bool, C.eval x 0 = majority 33 x)
    {t N : ℕ} (ht : 64 ≤ t) (hN : IsModulus t N)
    {cs : List (List ℕ)} (hlen : cs.length = 33)
    (hcs : ∀ c ∈ cs, IsDecList t N c) :
    (majorityLane C decoder (t, N, cs) 0).depth ≤ paramΓ t - 1 ∧
    (majorityLane C decoder (t, N, cs) 0).size ≤ 1200 * t * paramΛ t ^ 3 ∧
    ∀ x : List Bool, (majorityLane C decoder (t, N, cs) 0).eval (fun i => x.getD i false) 0 =
      laneIdentFn t N cs x := by
  have hg (k : Fin 33) :=
    hdec t N ht hN _ (dec_list_at hcs (i := 0 + k.val) (by rw [hlen, Nat.zero_add]; exact k.isLt))
  refine ⟨?_, ?_, ?_⟩
  · refine (majority_lane_depth_le C decoder _ _ _ hdepth
      (fun k => (hg k).1)).trans ?_
    exact (Nat.le_succ _).trans (lane_depth_bound ht)
  · refine (majority_lane_size_le C decoder _ _ _ hsize
      (fun k => (hg k).2.1)).trans ?_
    calc
      33 * (17 * t * paramΛ t ^ 3) + 5544 ≤
          (33 * (17 * t * paramΛ t ^ 3) + 5544) + (33 * (17 * t * paramΛ t ^ 3) + 5544) :=
        Nat.le_add_right _ _
      _ =
          66 * (17 * t * paramΛ t ^ 3) + 2 * 5544 := by ring
      _ ≤ _ := (Nat.le_succ _).trans (lane_gadget_size_bound ht)
  · intro x
    rw [majority_lane_eval _ _ _ _ _ hmajority, laneIdentFn]
    congr 1
    funext k
    calc
      _ = dec t N (cs.getD (0 + k.val) []) (fun i => x.getD i false) := (hg k).2.2 _
      _ = _ := by rw [Nat.zero_add]

end LevelledHE.Lib.DecCircuit

end
