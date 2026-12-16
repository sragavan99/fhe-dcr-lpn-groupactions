module

public import LevelledHE.Defs.G.LevelledCorrectness
public import LevelledHE.Lib.GLevelled.Circuit

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open Cslib.Circuits
open G
open P2 (BooleanCircuit LevelledVoteGate levelledVoteSignature levelledVoteInterpretation)

private def voteGateCode (C : BooleanCircuit) (L : ℕ) (node : LevelledNode C) :
    LevelledVoteGate × List ℕ :=
  if node.1 = 0 then
    (.identity, [node.2.toNat])
  else
    let op := match nodeType C.2 node.2 node.1 with
      | .ident => LevelledVoteGate.identity
      | .nand => LevelledVoteGate.nand
    (op, (P2.levelledOperandNodes C node).map fun operand =>
      C.1 + P2.levelledNodeIndex C (G.levelledNodes C L) operand)

private theorem levelledVoteCircuit_exists (C : BooleanCircuit) (L : ℕ) (hDepth : C.depth ≤ L) :
    ∃ (V : Circuit levelledVoteSignature C.1 1) (h : V.size = (G.levelledNodes C L).length),
      G.levelledVoteCircuit C L = some V ∧
      (∀ u : Fin V.size, (V.program.lines u).code =
        voteGateCode C L ((G.levelledNodes C L).get (Fin.cast h u))) ∧
      ∃ u : Fin V.size, V.outputs 0 = .gate u ∧ u.val = levelledOutputIndex C L ∧
        (G.levelledNodes C L).get (Fin.cast h u) = P2.levelledOutput C L := by
  let nodes := G.levelledNodes C L
  let gates := nodes.map (voteGateCode C L)
  let code : List (levelledVoteSignature.Op × List ℕ) × List ℕ :=
    (gates, [C.1 + levelledOutputIndex C L])
  have hOut : levelledOutputIndex C L < nodes.length :=
    levelledNodeIndex_lt_length (levelledOutput_mem C L hDepth)
  have hCode : (Circuit.ofCode (σ := levelledVoteSignature) C.1 1 code).isSome := by
    apply Circuit.isSome_ofCode_iff.mpr
    refine ⟨?_, rfl, ?_⟩
    · apply Program.isCodeFrom_of_getElem
      intro j hj
      have ht : j < nodes.length := by
        simpa only [code, gates, List.length_map] using hj
      let idx : Fin nodes.length := ⟨j, ht⟩
      let node := nodes.get idx
      have hm := List.get_mem nodes idx
      change (gates[j]).2.length = levelledVoteSignature.Arity (gates[j]).1 ∧
        ∀ k ∈ gates[j].2, k < C.1 + 0 + j
      simp only [gates, List.getElem_map]
      change (voteGateCode C L node).2.length = levelledVoteSignature.Arity (voteGateCode C L node).1 ∧
        ∀ k ∈ (voteGateCode C L node).2, k < C.1 + 0 + j
      by_cases hz : node.1 = 0
      · obtain ⟨i, hi⟩ := levelledNodes_input hm hz
        change node.2 = .input i at hi
        rw [voteGateCode, ite_eq_left hz]
        refine ⟨rfl, ?_⟩
        intro k hk
        change k ∈ [node.2.toNat] at hk
        rw [List.mem_singleton, hi, Wire.toNat_input] at hk
        subst k
        exact i.isLt.trans_le (Nat.le_add_right _ _)
      · have hpos : 0 < node.1 := Nat.pos_of_ne_zero hz
        simp only [voteGateCode, ite_eq_right hz, List.length_map, List.mem_map, Nat.add_zero]
        refine ⟨?_, ?_⟩
        · cases hw : node.2 with
          | input i => simp only [P2.levelledOperandNodes, hw, operandWires, nodeType,
              List.length_map, List.length_singleton]
          | gate i =>
            by_cases h : layerOf C.2 (.gate i) = node.1
            · simp only [P2.levelledOperandNodes, hw, operandWires, nodeType, ite_eq_left h,
                List.length_map, List.length_cons, List.length_nil]
            · simp only [P2.levelledOperandNodes, hw, operandWires, nodeType, ite_eq_right h,
                List.length_map, List.length_singleton]
        · rintro k ⟨operand, hop, rfl⟩
          exact Nat.add_lt_add_left (levelledOperand_index_lt idx hpos hop) _
    · intro i hi
      change i ∈ [C.1 + levelledOutputIndex C L] at hi
      rw [List.mem_singleton] at hi
      subst i
      exact Nat.add_lt_add_left (by simpa only [code, gates, List.length_map] using hOut) _
  obtain ⟨V, hVote⟩ := Option.isSome_iff_exists.mp hCode
  have hVCode := Circuit.code_of_ofCode_eq_some hVote
  have hSize : V.size = nodes.length := by
    calc
      V.size = V.program.code.length := (Program.length_code V.program).symm
      _ = gates.length := congrArg (fun x => x.1.length) hVCode
      _ = nodes.length := List.length_map _
  refine ⟨V, hSize, hVote, ?_, ?_⟩
  · intro u
    have hu := V.program.getD_code u (LevelledVoteGate.identity, [])
    have hfirst : V.program.code = gates := congrArg Prod.fst hVCode
    rw [hfirst, List.getD_eq_getElem _ _ (by simpa only [gates, List.length_map, Fin.val_cast] using
      (Fin.cast hSize u).isLt), List.getElem_map] at hu
    exact hu.symm
  · let u : Fin V.size := ⟨levelledOutputIndex C L, hSize.symm ▸ hOut⟩
    refine ⟨u, ?_, rfl, get_levelledNodeIndex (levelledOutput_mem C L hDepth)⟩
    apply Wire.toNat_injective
    have hsecond : List.ofFn (fun j => (V.outputs j).toNat) =
        [C.1 + levelledOutputIndex C L] := congrArg Prod.snd hVCode
    simpa only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, Wire.toNat_gate,
      u] using hsecond

private def identityLine {n k : ℕ} (w : Wire n k) : Line levelledVoteSignature n k :=
  ⟨.identity, fun _ => w⟩

private def nandLine {n k : ℕ} (w₀ w₁ : Wire n k) : Line levelledVoteSignature n k :=
  ⟨.nand, Fin.cases w₀ (fun _ => w₁)⟩

private theorem identityLine_code {n k : ℕ} (w : Wire n k) :
    (identityLine w).code = (.identity, [w.toNat]) := by
  simp only [identityLine, Line.code, List.ofFn_succ, List.ofFn_zero]

private theorem nandLine_code {n k : ℕ} (w₀ w₁ : Wire n k) :
    (nandLine w₀ w₁).code = (.nand, [w₀.toNat, w₁.toNat]) := by
  simp only [nandLine, Line.code, List.ofFn_succ, List.ofFn_zero, Fin.cases_zero, Fin.cases_succ]

private theorem line_of_code_eq {n k : ℕ} {line other : Line levelledVoteSignature n k}
    (h : line.code = other.code) : line = other := by
  exact Option.some.inj (by rw [← Line.ofCode_code line, h, Line.ofCode_code])

private theorem initial_voteLine {C : BooleanCircuit} {L : ℕ}
    {V : Circuit levelledVoteSignature C.1 1} {h : V.size = (G.levelledNodes C L).length}
    {u : Fin V.size} {i : Fin C.1}
    (hCode : (V.program.lines u).code =
      voteGateCode C L ((G.levelledNodes C L).get (Fin.cast h u)))
    (hZero : ((G.levelledNodes C L).get (Fin.cast h u)).1 = 0)
    (hIn : ((G.levelledNodes C L).get (Fin.cast h u)).2 = .input i) :
    V.program.lines u = identityLine (.input i) := by
  apply line_of_code_eq
  rw [hCode, voteGateCode, ite_eq_left hZero, hIn, identityLine_code]
  rfl

private theorem identity_voteLine {C : BooleanCircuit} {L : ℕ}
    {V : Circuit levelledVoteSignature C.1 1} {h : V.size = (G.levelledNodes C L).length}
    {u : Fin V.size}
    (hCode : (V.program.lines u).code =
      voteGateCode C L ((G.levelledNodes C L).get (Fin.cast h u)))
    (hPos : 0 < ((G.levelledNodes C L).get (Fin.cast h u)).1)
    (hOp : nodeType C.2 ((G.levelledNodes C L).get (Fin.cast h u)).2
        ((G.levelledNodes C L).get (Fin.cast h u)).1 = .ident) :
    let node := (G.levelledNodes C L).get (Fin.cast h u)
    let operand : LevelledNode C := (node.1 - 1, node.2)
    ∃ j : Fin V.size, (G.levelledNodes C L).get (Fin.cast h j) = operand ∧
      (P2.levelledOperandNodes C node) = [operand] ∧ V.program.lines u = identityLine (.gate j) ∧
      P2.levelledNodeIndex C (G.levelledNodes C L) operand = j.val := by
  intro node operand
  change 0 < node.1 at hPos
  have hList : P2.levelledOperandNodes C node = [operand] := by
    cases hw : node.2 with
    | input i => simp only [P2.levelledOperandNodes, hw, operandWires, List.map_cons,
        List.map_nil, operand]
    | gate i =>
      change nodeType C.2 node.2 node.1 = _ at hOp
      have hdepth : layerOf C.2 (.gate i) ≠ node.1 := by
        simpa only [hw, nodeType, ite_eq_right_iff, reduceCtorEq, false_or] using hOp
      simp only [P2.levelledOperandNodes, hw, operandWires, ite_eq_right hdepth, List.map_cons,
        List.map_nil, operand]
  have hMem : operand ∈ G.levelledNodes C L := by
    apply levelledOperand_mem (List.get_mem _ (Fin.cast h u)) hPos
    rw [hList]
    exact List.mem_singleton_self _
  let id : Fin (G.levelledNodes C L).length := ⟨_, levelledNodeIndex_lt_length hMem⟩
  let j := Fin.cast h.symm id
  refine ⟨j, ?_, hList, ?_, rfl⟩
  · simpa only [j, Fin.cast_cast, Fin.cast_eq_self] using get_levelledNodeIndex hMem
  · apply line_of_code_eq
    rw [hCode, identityLine_code]
    change voteGateCode C L node = _
    change nodeType C.2 node.2 node.1 = _ at hOp
    simp only [voteGateCode, ite_eq_right (Nat.ne_of_gt hPos), hOp, hList, List.map_cons,
      List.map_nil, Wire.toNat_gate, j, Fin.val_cast, id]

private theorem nand_voteLine {C : BooleanCircuit} {L : ℕ}
    {V : Circuit levelledVoteSignature C.1 1} {h : V.size = (G.levelledNodes C L).length}
    {u : Fin V.size} {i : Fin C.2.size}
    (hCode : (V.program.lines u).code =
      voteGateCode C L ((G.levelledNodes C L).get (Fin.cast h u)))
    (hPos : 0 < ((G.levelledNodes C L).get (Fin.cast h u)).1)
    (hWire : ((G.levelledNodes C L).get (Fin.cast h u)).2 = .gate i)
    (hLayer : layerOf C.2 (.gate i) = ((G.levelledNodes C L).get (Fin.cast h u)).1) :
    let node := (G.levelledNodes C L).get (Fin.cast h u)
    let left : LevelledNode C := (node.1 - 1, (C.2.program.lines i).wires 0)
    let right : LevelledNode C := (node.1 - 1, (C.2.program.lines i).wires 1)
    ∃ j k : Fin V.size,
      (G.levelledNodes C L).get (Fin.cast h j) = left ∧
      (G.levelledNodes C L).get (Fin.cast h k) = right ∧
      P2.levelledOperandNodes C node = [left, right] ∧
      V.program.lines u = nandLine (.gate j) (.gate k) ∧
      P2.levelledNodeIndex C (G.levelledNodes C L) left = j.val ∧
      P2.levelledNodeIndex C (G.levelledNodes C L) right = k.val := by
  intro node left right
  change 0 < node.1 at hPos
  change node.2 = .gate i at hWire
  change layerOf C.2 (.gate i) = node.1 at hLayer
  have hList : P2.levelledOperandNodes C node = [left, right] := by
    simp only [P2.levelledOperandNodes, hWire, operandWires, ite_eq_left hLayer, List.map_cons,
      List.map_nil, left, right]
  have hMem {w : LevelledNode C} (hm : w ∈ [left, right]) : w ∈ G.levelledNodes C L := by
    apply levelledOperand_mem (List.get_mem _ (Fin.cast h u)) hPos
    rwa [hList]
  have hLeft : left ∈ G.levelledNodes C L := hMem (List.mem_cons_self ..)
  have hRight : right ∈ G.levelledNodes C L := hMem (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  let ji : Fin (G.levelledNodes C L).length := ⟨_, levelledNodeIndex_lt_length hLeft⟩
  let ki : Fin (G.levelledNodes C L).length := ⟨_, levelledNodeIndex_lt_length hRight⟩
  let j := Fin.cast h.symm ji
  let k := Fin.cast h.symm ki
  refine ⟨j, k, ?_, ?_, hList, ?_, rfl, rfl⟩
  · simpa only [j, Fin.cast_cast, Fin.cast_eq_self] using get_levelledNodeIndex hLeft
  · simpa only [k, Fin.cast_cast, Fin.cast_eq_self] using get_levelledNodeIndex hRight
  · apply line_of_code_eq
    rw [hCode, nandLine_code]
    change voteGateCode C L node = _
    simp only [voteGateCode, ite_eq_right (Nat.ne_of_gt hPos), hWire, nodeType, ite_eq_left hLayer,
      hList, List.map_cons, List.map_nil, Wire.toNat_gate, j, k, Fin.val_cast, ji, ki]

private theorem program_fanInAtMost {n k limit : ℕ} (prog : Program levelledVoteSignature n k)
    (h : ∀ op, levelledVoteSignature.Arity op ≤ limit) : prog.FanInAtMost limit := by
  induction prog with
  | empty => trivial
  | gate _ line ih => exact ⟨ih, h line.op⟩

private theorem good_operand_gate {p : Params} {L : ℕ} {C : BooleanCircuit}
    {D : GroupAction p.b} (s : LevelledLaneSetting p L C D)
    (run : LevelledTrace p C L D.pointBits)
    {V : Circuit levelledVoteSignature C.1 1} {h : V.size = (G.levelledNodes C L).length}
    {j : Fin V.size} {operand : LevelledNode C}
    (hj : (G.levelledNodes C L).get (Fin.cast h j) = operand)
    (hi : P2.levelledNodeIndex C (G.levelledNodes C L) operand = j.val) :
    (∃ hj' : P2.levelledNodeIndex C (G.levelledNodes C L) operand < (G.levelledNodes C L).length,
      LaneVotes.IsGood (7 / 10) s.correctLane (s.nodeValue operand)
        (LevelledLaneSetting.gateBundle run ⟨_, hj'⟩)) ↔
    LaneVotes.IsGood (7 / 10) s.correctLane
      (Wire.elim s.bits (fun k => s.nodeValue ((G.levelledNodes C L).get (Fin.cast h k))) (.gate j))
      ((LevelledLaneSetting.voteTrace h run).bundle s.inputBundles (.gate j)) := by
  simp only [hi, Wire.elim, LaneVotes.Trace.bundle, LevelledLaneSetting.voteTrace, hj]
  constructor
  · rintro ⟨_, hgood⟩
    exact hgood
  · intro hgood
    exact ⟨(Fin.cast h j).isLt, hgood⟩

private theorem voteLine_correct {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}
    (s : LevelledLaneSetting p L C D)
    {V : Circuit levelledVoteSignature C.1 1} {h : V.size = (G.levelledNodes C L).length}
    {u : Fin V.size}
    (hCode : (V.program.lines u).code =
      voteGateCode C L ((G.levelledNodes C L).get (Fin.cast h u))) :
    let node := fun j => (G.levelledNodes C L).get (Fin.cast h j)
    let value := fun j => s.nodeValue (node j)
    let depths := fun j => (node j).1 + 1
    (V.program.lines u).eval levelledVoteInterpretation s.bits value = value u ∧
    (V.program.lines u).eval (depthInterpretation fun _ => 1) (fun _ => 0) depths = depths u ∧
    ∀ (run : LevelledTrace p C L D.pointBits),
      (s.goodOperands (Fin.cast h u) run ↔ ∀ i,
        let w := (V.program.lines u).wires i
        LaneVotes.IsGood (7 / 10) s.correctLane (Wire.elim s.bits value w)
          ((LevelledLaneSetting.voteTrace h run).bundle s.inputBundles w)) := by
  intro node value depths
  have hu : node u ∈ G.levelledNodes C L := List.get_mem _ _
  by_cases hz : (node u).1 = 0
  · obtain ⟨i, hi⟩ := levelledNodes_input hu hz
    change (node u).2 = .input i at hi
    have hline := initial_voteLine hCode hz hi
    have hv : value u = s.bits i := by
      change wireValue C.2 s.bits (node u).2 = s.bits i
      rw [hi]
      rfl
    have hval : (V.program.lines u).eval levelledVoteInterpretation s.bits value = value u := by
      rw [hline, hv]
      rfl
    have hd : (V.program.lines u).eval (depthInterpretation fun _ => 1) (fun _ => 0) depths =
        depths u := by
      rw [hline]
      change 1 = (node u).1 + 1
      rw [hz, Nat.zero_add]
    refine ⟨hval, hd, ?_⟩
    intro run
    have hGood : s.goodOperands (Fin.cast h u) run ↔
        LaneVotes.IsGood (7 / 10) s.correctLane (s.bits i) (s.inputBundles i) := by
      unfold LevelledLaneSetting.goodOperands
      change (if (node u).1 = 0 then
          (∃ hi : (node u).2.toNat < C.1,
            LaneVotes.IsGood (7 / 10) s.correctLane (value u)
              (s.inputBundles ⟨(node u).2.toNat, hi⟩)) else _) ↔ _
      simp only [ite_eq_left hz, hi, Wire.toNat_input, hv]
      exact ⟨fun ⟨_, hg⟩ => hg, fun hg => ⟨i.isLt, hg⟩⟩
    rw [hline, hGood]
    simp only [identityLine, Wire.elim, LaneVotes.Trace.bundle, Fin.forall_fin_one]
  · have hp : 0 < (node u).1 := Nat.pos_of_ne_zero hz
    by_cases hOp : nodeType C.2 (node u).2 (node u).1 = .ident
    · obtain ⟨j, hj, hList, hline, hIndex⟩ := identity_voteLine hCode hp hOp
      change node j = ((node u).1 - 1, (node u).2) at hj
      have hv : value j = value u := by
        change s.nodeValue (node j) = s.nodeValue (node u)
        rw [hj]
        rfl
      have hval : (V.program.lines u).eval levelledVoteInterpretation s.bits value = value u := by
        rw [hline, ← hv]
        rfl
      have hd : (V.program.lines u).eval (depthInterpretation fun _ => 1) (fun _ => 0) depths =
          depths u := by
        rw [hline]
        change max 0 (depths j) + 1 = depths u
        rw [Nat.zero_max]
        change (node j).1 + 1 + 1 = (node u).1 + 1
        rw [hj]
        change (node u).1 - 1 + 1 + 1 = _
        omega
      refine ⟨hval, hd, ?_⟩
      intro run
      rw [hline]
      unfold LevelledLaneSetting.goodOperands
      change (if (node u).1 = 0 then _ else
        ∀ operand ∈ P2.levelledOperandNodes C (node u), _) ↔ _
      rw [ite_eq_right hz, hList]
      simp only [List.mem_singleton, forall_eq, identityLine, Fin.forall_fin_one]
      exact good_operand_gate s run hj hIndex
    · obtain ⟨i, hi, hLayer⟩ : ∃ i, (node u).2 = .gate i ∧
          layerOf C.2 (.gate i) = (node u).1 := by
        cases hw : (node u).2 with
        | input i => exact (hOp (by simp only [hw, nodeType])).elim
        | gate i =>
          refine ⟨i, rfl, ?_⟩
          by_contra hNot
          exact hOp (by simp only [hw, nodeType, ite_eq_right hNot])
      obtain ⟨j, k, hj, hk, hList, hline, hIndexJ, hIndexK⟩ := nand_voteLine hCode hp hi hLayer
      change node j = ((node u).1 - 1, (C.2.program.lines i).wires 0) at hj
      change node k = ((node u).1 - 1, (C.2.program.lines i).wires 1) at hk
      have hval : (V.program.lines u).eval levelledVoteInterpretation s.bits value = value u := by
        rw [hline]
        change (!(value j && value k)) = value u
        change (!((wireValue C.2 s.bits (node j).2) &&
          (wireValue C.2 s.bits (node k).2))) = wireValue C.2 s.bits (node u).2
        rw [hj, hk, hi, Lib.Lanes.wireValue_gate]
      have hd : (V.program.lines u).eval (depthInterpretation fun _ => 1) (fun _ => 0) depths =
          depths u := by
        rw [hline]
        change max (max 0 (depths j)) (depths k) + 1 = depths u
        rw [Nat.zero_max]
        change max ((node j).1 + 1) ((node k).1 + 1) + 1 = (node u).1 + 1
        rw [hj, hk]
        change max ((node u).1 - 1 + 1) ((node u).1 - 1 + 1) + 1 = _
        rw [Nat.max_self]
        omega
      refine ⟨hval, hd, ?_⟩
      intro run
      rw [hline]
      unfold LevelledLaneSetting.goodOperands
      change (if (node u).1 = 0 then _ else
        ∀ operand ∈ P2.levelledOperandNodes C (node u), _) ↔ _
      rw [ite_eq_right hz, hList]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
        forall_eq, nandLine, Fin.forall_fin_two, Fin.cases_zero, Fin.isValue]
      exact and_congr (good_operand_gate s run hj hIndexJ) (good_operand_gate s run hk hIndexK)

/-- The literal vote plan computes the original values, with the same operand goodness
condition after tagging. Its initial wires are retained as external singleton bundles. -/
theorem levelledVoteCircuit_spec {p : Params} {L : ℕ} {C : BooleanCircuit} {D : GroupAction p.b}
    (s : LevelledLaneSetting p L C D) :
    ∃ (V : Circuit levelledVoteSignature C.1 1) (h : V.size = (G.levelledNodes C L).length),
      G.levelledVoteCircuit C L = some V ∧ V.depth ≤ L + 1 ∧ V.FanInAtMost 2 ∧
      V.eval levelledVoteInterpretation s.bits 0 = C.eval s.bits ∧
      (∃ u : Fin V.size, V.outputs 0 = .gate u ∧ u.val = levelledOutputIndex C L ∧
        (G.levelledNodes C L).get (Fin.cast h u) = P2.levelledOutput C L) ∧
      ∀ (run : LevelledTrace p C L D.pointBits) (u : Fin V.size),
        let value := V.program.trace levelledVoteInterpretation s.bits
        let node := Fin.cast h u
        let tagged := LevelledLaneSetting.voteTrace h run
        value (.gate u) = s.nodeValue ((G.levelledNodes C L).get node) ∧
        (s.goodOperands node run ↔ ∀ i,
          let w := (V.program.lines u).wires i
          LaneVotes.IsGood (7 / 10) s.correctLane (value w) (tagged.bundle s.inputBundles w)) := by
  obtain ⟨V, h, hVote, hCode, out, hOut, hiOut, hNodeOut⟩ :=
    levelledVoteCircuit_exists C L s.depthPermitted
  let node := fun u : Fin V.size => (G.levelledNodes C L).get (Fin.cast h u)
  let value := fun u => s.nodeValue (node u)
  let depths := fun u => (node u).1 + 1
  have hValues : value = V.program.eval levelledVoteInterpretation s.bits :=
    V.program.eq_eval_of_forall_lines_eval levelledVoteInterpretation s.bits value
      (fun u => (voteLine_correct s (hCode u)).1)
  have hDepths : depths = V.program.depths :=
    V.program.eq_eval_of_forall_lines_eval (depthInterpretation fun _ => 1) (fun _ => 0) depths
      (fun u => (voteLine_correct s (hCode u)).2.1)
  have hd : V.depth ≤ L + 1 := by
    rw [← Circuit.depthWith_one]
    apply (Circuit.depthWith_le_iff 1 V).mpr
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi, hOut]
    change V.program.depthsWith 1 out ≤ _
    rw [Program.depthsWith_one, ← hDepths]
    exact Nat.add_le_add_right (levelledNodes_layer_le (List.get_mem _ (Fin.cast h out))) 1
  have hv : V.eval levelledVoteInterpretation s.bits 0 = C.eval s.bits := by
    change V.program.trace levelledVoteInterpretation s.bits (V.outputs 0) = _
    rw [hOut]
    change V.program.eval levelledVoteInterpretation s.bits out = _
    rw [← hValues]
    change s.nodeValue (node out) = _
    change node out = _ at hNodeOut
    rw [hNodeOut]
    rfl
  refine ⟨V, h, hVote, hd, program_fanInAtMost V.program (by intro op; cases op <;> decide),
    hv, ⟨out, hOut, hiOut, hNodeOut⟩, ?_⟩
  intro run u
  constructor
  · exact (congrFun hValues u).symm
  · have ho := (voteLine_correct s (hCode u)).2.2 run
    change s.goodOperands (Fin.cast h u) run ↔ ∀ i,
      LaneVotes.IsGood (7 / 10) s.correctLane
        (Wire.elim s.bits (V.program.eval levelledVoteInterpretation s.bits) ((V.program.lines u).wires i))
        ((LevelledLaneSetting.voteTrace h run).bundle s.inputBundles ((V.program.lines u).wires i))
    rw [← hValues]
    exact ho

end LevelledHE.Lib.GLevelled
end
