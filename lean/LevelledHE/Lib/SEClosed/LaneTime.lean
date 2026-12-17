module

public import LevelledHE.Defs.SE.ClosedTiming
public import LevelledHE.Defs.SE.SlotMachines
public import LevelledHE.Statements.lem_se_lane_cost
import LevelledHE.Lib.Main.Clock
import LevelledHE.Lib.SELevelled.LaneSupport
import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.Efficiency.ParameterInput
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Probabilistic.PPT.Composition

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime
open Cslib.Encoding (length_encProd)
open Lib.SELevelled (eval_draw_bind eval_draw_pure range_laneRun)

private def decodeLanePair (word : List Bool) : SE.Pair :=
  (ofBits (undelimit word), ofBits (dropDelimited word))

private theorem decodeLanePair_polyTime : ComputableInPolyTime decodeLanePair encBits SE.encSEPair :=
  (bitsToNat.comp ComputableInPolyTime.undelimit).prod (bitsToNat.comp ComputableInPolyTime.dropDelimited)

private theorem decodeLanePair_enc (c : SE.Pair) : decodeLanePair (SE.encSEPair c) = c := by
  simp only [decodeLanePair, encProd_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    ofBits_encNat]

/-- Cap the clock of the local lane machine in the full encoded input length and recover
its typed pair output. The cap preserves the output law on mixed closed-bundle supports. -/
theorem closedLane_exists_ppt (hlane : Statements.lem_se_lane_cost) :
    ∃ lane : SE.LaneInput → ProbComp SE.Pair,
      IsPPTOn SE.encSELaneInput SE.encSEPair lane ∧
      ∀ a ∈ SE.LaneInvocationSupported, (lane a).eval = (SE.laneComputation a).eval := by
  obtain ⟨p, ⟨T, hT, hb⟩, _⟩ := hlane
  have hEnc : TimedOn SE.encSELaneInput encBits
      (fun a => SE.encSEPair <$> SE.laneComputation a)
      (fun _ : Unit => SE.LaneInvocationSupported)
      (fun _ a => p.eval (a.lam + (SE.encPairLists a.operands).length)) :=
    ⟨T, computesInTimeOn_iff_encoded.mp hT, fun _ a ha => hb 0 a (Or.inr ha)⟩
  obtain ⟨raw, hraw, heq⟩ := Main.timedOn_clock hEnc
    (g := p.eval) (PolynomiallyBounded.polynomial_eval p) (fun _ a _ => by
      apply Polynomial.eval_mono
      simp only [SE.encSELaneInput_apply, SE.encSELaneInputFields, length_encProd,
        encUnary_apply, List.length_replicate]
      omega)
  refine ⟨fun a => decodeLanePair <$> raw a, hraw.map decodeLanePair_polyTime, ?_⟩
  intro a ha
  rw [ProbComp.eval_map, heq () a ha, ProbComp.eval_map, PMF.map_comp]
  have hId : decodeLanePair ∘ SE.encSEPair = id := funext decodeLanePair_enc
  rw [hId, PMF.map_id]

/-- One self-transition supplies both the derived inputs and every slot layer. -/
def closedLaneInput (lam : ℕ) (d : SE.TransitionData) (nand : Bool)
    (operands : List (List SE.Pair)) : SE.LaneInput :=
  ⟨lam, d.N, List.replicate ((SE.params lam).Gamma + 1) d.monomials, nand, operands⟩

abbrev LaneArgs := ℕ × SE.TransitionData × Bool × List (List SE.Pair)
abbrev encLaneArgs : LaneArgs ↪ List Bool :=
  encProd encUnary (encProd SE.encSETransitionData (encProd encBool SE.encPairLists))

theorem closedLaneInput_polyTime :
    ComputableInPolyTime (fun a : LaneArgs => closedLaneInput a.1 a.2.1 a.2.2.1 a.2.2.2)
      encLaneArgs SE.encSELaneInput := by
  have ha := id' (encIn := encLaneArgs)
  have hΓ := SECircuit.paramGamma_unary.comp (Efficiency.unary_logLam.comp ha.fst')
  have hrows := SE.encSETransitionData_monomials_polyTime ha.snd'.fst'
  exact SE.encSELaneInput_mk_polyTime ha.fst' (SE.encSETransitionData_N_polyTime ha.snd'.fst')
    (replicate (unary_add' hΓ (const 1)) hrows) ha.snd'.snd'.fst' ha.snd'.snd'.snd'

private theorem runSlots_congr_prefix {π : SE.TransitionParams} (C : LeveledCircuit)
    (inputs : List SE.Pair) (coins : ℕ → ℕ → SE.SlotCoins π)
    (keys keys' : ℕ → SE.TransitionPublic π) (h : ℕ)
    (hk : ∀ j < h, keys j = keys' j) :
    SE.runSlots keys C inputs coins h = SE.runSlots keys' C inputs coins h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [SE.runSlots, ih (fun j hj => hk j (Nat.lt_succ_of_lt hj)), hk h (Nat.lt_succ_self h)]

/-- Repeating the parsed table preserves the closed lane's choices and slot tape exactly. -/
theorem closedLaneInput_law (lam : ℕ) (d : SE.TransitionData) (nand : Bool)
    (operands : List (List SE.Pair)) :
    SE.laneComputation (closedLaneInput lam d nand operands) =
      (SE.closedLane (SE.params lam) (d.toPublic (SE.params lam).toTransitionParams)
        (SE.derivedInputs (d.toPublic (SE.params lam).toTransitionParams))
        (if nand then .nand else .ident) operands).run := by
  let p := SE.params lam
  let tables := List.replicate (p.Gamma + 1) d.monomials
  let pub := d.toPublic p.toTransitionParams
  let ty := if nand then NodeType.nand else NodeType.ident
  let first := (SE.laneTables p d.N tables).1
  let rest := (SE.laneTables p d.N tables).2
  have hrow (j : ℕ) (hj : j < p.Gamma + 1) : tables.getD j [] = d.monomials := by
    have hlt : j < tables.length := by simpa only [tables, List.length_replicate] using hj
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [tables, List.getElem_replicate]
  have hfirst : first = pub := by
    simp only [first, pub, SE.laneTables, hrow 0 (Nat.succ_pos _)]
  have hrest : ∀ j < p.Gamma, rest j = pub := by
    intro j hj
    simp only [rest, pub, SE.laneTables, hrow (j + 1) (Nat.succ_lt_succ hj)]
  change (SE.laneWithInputs p d.N rest (SE.derivedInputs first) ty operands).run =
    (SE.laneWithInputs p d.N (fun _ => pub) (SE.derivedInputs pub) ty operands).run
  rw [hfirst]
  apply congrArg SE.DrawComp.run
  unfold SE.laneWithInputs
  apply congrArg (fun f => SE.selectLaneInputs operands >>= f)
  funext sel
  unfold SE.laneWithSelections SE.laneRun
  apply congrArg (fun f => SE.drawRunCoins p.toTransitionParams (SE.laneCircuit p.t p.ell d.N ty sel) >>= f)
  funext coins
  rw [runSlots_congr_prefix _ _ _ rest (fun _ => pub) p.Gamma hrest]

/-- Parsed modulus bounds also control the output of an arbitrary closed lane. -/
theorem closedLane_range {lam : ℕ} (ht : SE.SetupTests lam) (d : SE.TransitionData)
    (hN : SE.IsKeyModulus (SE.params lam).toTransitionParams d.N)
    (ty : NodeType) (operands : List (List SE.Pair)) {c : SE.Pair}
    (hc : c ∈ (SE.closedLane (SE.params lam) (d.toPublic (SE.params lam).toTransitionParams)
      (SE.derivedInputs (d.toPublic (SE.params lam).toTransitionParams)) ty operands).run.eval.support) :
    SE.PairInRange d.N c := by
  have hN1 : 1 < d.N := (one_lt_pow₀ (by decide : 1 < (2 : ℕ))
    (by have := ht.t_ge; omega : 2 * (SE.params lam).t - 2 ≠ 0)).trans_le hN.2.1
  have hΓ : 0 < (SE.params lam).Gamma := by
    change 0 < paramΓ (SE.params lam).t
    unfold paramΓ
    omega
  unfold SE.closedLane SE.laneWithInputs at hc
  rw [eval_draw_bind, PMF.mem_support_bind_iff] at hc
  obtain ⟨selected, _, hc⟩ := hc
  exact range_laneRun hN1 _ hΓ _ (fun _ => rfl) _ _ hc

end LevelledHE.Lib.SEClosed

end
