module

public import LevelledHE.Lib.SEInfraAlt.EvalSchedule
public import LevelledHE.Lib.SEInfraAlt.EvalKeyDecode
public import CslibFrontier.Computability.Probabilistic.Traverse
public import LevelledHE.Lib.SEClosed.LaneTime
public import LevelledHE.Proofs.lem_se_lane_cost
import CslibFrontier.Computability.Probabilistic.PPT.Cases
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The same strict lane wrapper is valid for closed tables and parsed ordinary levelled tables. -/
noncomputable def evalLaneKernel : SE.LaneInput → ProbComp SE.Pair := by
  exact (SEClosed.closedLane_exists_ppt lem_se_lane_cost).choose

theorem evalLaneKernel_ppt : IsPPTOn SE.encSELaneInput SE.encSEPair evalLaneKernel :=
  (SEClosed.closedLane_exists_ppt lem_se_lane_cost).choose_spec.1

theorem evalLaneKernel_law {a : SE.LaneInput} (ha : a ∈ SE.LaneInvocationSupported) :
    (evalLaneKernel a).eval = (SE.laneComputation a).eval :=
  (SEClosed.closedLane_exists_ppt lem_se_lane_cost).choose_spec.2 a ha

/-- Keep the representatives bounded by the unchanged modulus even for synthetic loop states.
Reachable parsed states already satisfy that bound. -/
noncomputable def boundedEvalLane (a : SE.LaneInput) : ProbComp SE.Pair :=
  SE.canonicalPair (max 1 a.N) <$> evalLaneKernel a

theorem boundedEvalLane_ppt : IsPPTOn SE.encSELaneInput SE.encSEPair boundedEvalLane := by
  have hin := fst SE.encSELaneInput SE.encSEPair
  have hn := binary_max' (const 1) (SE.encSELaneInput_N_polyTime hin)
  exact evalLaneKernel_ppt.map_with (canonicalPair_polyTime.comp (hn.prod (snd _ _)))

theorem boundedEvalLane_range {a : SE.LaneInput} {c : SE.Pair} (hc : c ∈ (boundedEvalLane a).eval.support) :
    SE.PairInRange (max 1 a.N) c := by
  rw [boundedEvalLane, ProbComp.eval_map, PMF.mem_support_map_iff] at hc
  obtain ⟨d, _, rfl⟩ := hc
  have hn : 0 < max 1 a.N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  exact ⟨Nat.mod_lt _ (pow_pos hn _), Nat.mod_lt _ (pow_pos hn _)⟩

structure SEEvalLayerInput where
  lam : ℕ
  N : ℕ
  tables : List (List SE.Pair)
  output : ℕ
  last : Bool
  normalCount : ℕ
  outputCount : ℕ
  previous : List (List SE.Pair)
  row : List SchemeScheduledNode

enc_structure encSEEvalLayerInput : SEEvalLayerInput where
  lam : encUnary,
  N : encNat,
  tables : (SE.encPairLists),
  output : encNat,
  last : encBool,
  normalCount : encUnary,
  outputCount : encUnary,
  previous : (SE.encPairLists),
  row : (encList encSchemeScheduledNode)

def layerLaneInput (a : SEEvalLayerInput) (spec : Bool × List ℕ) : SE.LaneInput :=
  ⟨a.lam, a.N, a.tables, spec.1, spec.2.map (fun w => a.previous.getD w [])⟩

theorem layerLaneInput_polyTime :
    ComputableInPolyTime (fun p : SEEvalLayerInput × (Bool × List ℕ) => layerLaneInput p.1 p.2)
      (encProd encSEEvalLayerInput (encProd encBool (encList encNat))) SE.encSELaneInput := by
  let spec := encProd encBool (encList encNat)
  let e := encProd encSEEvalLayerInput spec
  have p := fst encSEEvalLayerInput spec
  have s := snd encSEEvalLayerInput spec
  have p' := fst e encNat
  have i := snd e encNat
  have hBundles := mapWithInput (f := fun a w => a.1.previous.getD w []) s.snd'
    (listGetD_binary (encA := encList SE.encSEPair) (encL := SE.encPairLists) [] (encSEEvalLayerInput_previous_polyTime (p.comp p')) i)
  exact SE.encSELaneInput_mk_polyTime (encSEEvalLayerInput_lam_polyTime p)
    (encSEEvalLayerInput_N_polyTime p) (encSEEvalLayerInput_tables_polyTime p) s.fst' hBundles

def layerBundleCount (a : SEEvalLayerInput) (w : ℕ) : ℕ :=
  if w = a.output ∧ a.last = true then a.outputCount else a.normalCount

private theorem layerBundleCount_polyTime :
    ComputableInPolyTime (fun p : SEEvalLayerInput × ℕ => layerBundleCount p.1 p.2)
      (encProd encSEEvalLayerInput encUnary) encUnary := by
  have p := fst encSEEvalLayerInput encUnary
  have w := unary_to_binary.comp (snd encSEEvalLayerInput encUnary)
  have hlast := encSEEvalLayerInput_last_polyTime p
  have hLast : ComputableInPolyTime (fun p : SEEvalLayerInput × ℕ => decide (p.1.last = true))
      (encProd encSEEvalLayerInput encUnary) encBool :=
    hlast.of_enc_eq fun a => by cases a.1.last <;> rfl
  exact ite_decide (decide_and (w.decide_eq' (encSEEvalLayerInput_output_polyTime p)) hLast)
    (encSEEvalLayerInput_outputCount_polyTime p) (encSEEvalLayerInput_normalCount_polyTime p)

noncomputable def drawEvalBundle (a : SEEvalLayerInput) (w : ℕ) : ProbComp (List SE.Pair) :=
  match a.row.getD w none with
  | none => pure []
  | some spec => (List.range (layerBundleCount a w)).mapM fun _ => boundedEvalLane (layerLaneInput a spec)

private theorem drawEvalBundle_ppt :
    IsPPTOn (encProd encSEEvalLayerInput encUnary) (encList SE.encSEPair)
      (fun p : SEEvalLayerInput × ℕ => drawEvalBundle p.1 p.2) := by
  let e := encProd encSEEvalLayerInput encUnary
  have p := fst encSEEvalLayerInput encUnary
  have w := snd encSEEvalLayerInput encUnary
  have hNode : ComputableInPolyTime (fun q : SEEvalLayerInput × ℕ => q.1.row.getD q.2 none)
      e encSchemeScheduledNode :=
    listGetDWithInput (encSEEvalLayerInput_row_polyTime p) w none
  let spec (q : SEEvalLayerInput × ℕ) := (q.1.row.getD q.2 none).getD (false, [])
  have hSpec : ComputableInPolyTime spec e (encProd encBool (encList encNat)) :=
    optionGetDWithInput hNode (const (false, []))
  let site (q : SEEvalLayerInput × ℕ) : SE.LaneInput := layerLaneInput q.1 (spec q)
  have hSite : ComputableInPolyTime site e SE.encSELaneInput :=
    layerLaneInput_polyTime.comp (p.prod hSpec)
  let one (q : SEEvalLayerInput × ℕ) := boundedEvalLane (site q)
  have hOne : IsPPTOn e SE.encSEPair one :=
    boundedEvalLane_ppt.preprocess hSite
  let bundle (q : SEEvalLayerInput × ℕ) : ProbComp (List SE.Pair) :=
    (List.range (layerBundleCount q.1 q.2)).mapM (fun _ => one q)
  have hBundle : IsPPTOn e (encList SE.encSEPair) bundle :=
    IsPPTOn.mapMWith (program := fun q _ => one q) (hOne.preprocess (fst e encUnary))
      (range.comp layerBundleCount_polyTime)
  have hEmpty := (const (encIn := e) (encOut := encList SE.encSEPair) []).isPPTOn
  refine (IsPPTOn.cond (optionIsSome hNode) hBundle hEmpty).congr ?_
  intro a
  unfold drawEvalBundle
  cases h : a.1.row.getD a.2 none with
  | none => rfl
  | some s =>
    simp only [bundle, one, site, spec, h, Option.getD_some, Option.isSome_some, ite_true]

noncomputable def drawEvalLayer (a : SEEvalLayerInput) : ProbComp (List (List SE.Pair)) :=
  (List.range a.row.length).mapM (drawEvalBundle a)

theorem drawEvalLayer_ppt :
    IsPPTOn encSEEvalLayerInput SE.encPairLists drawEvalLayer :=
  IsPPTOn.mapMWith drawEvalBundle_ppt (range.comp (length_list' (encSEEvalLayerInput_row_polyTime id')))

end LevelledHE.Lib.SEInfraAlt

end
