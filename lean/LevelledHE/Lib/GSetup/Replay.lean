module

public import LevelledHE.Defs.G.Family
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput

@[expose] public section

namespace LevelledHE.Lib.GSetup

open G Cslib Cslib.Encoding Cslib.Probability
open Turing.MultiTapeTM (encSilentOption ComputableInPolyTime)

/-- A supported-time certificate gives a deterministic saved-coin evaluator on encoded
words. A uniform tape of any length at least the supported time bound implements the law. -/
theorem timedOn_exists_replay {ι α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {program : α → ProbComp β} {supported : ι → Set α} {bound : ι → α → ℕ}
    (h : TimedOn encIn encOut program supported bound) :
    ∃ evaluate : List Bool × List Bool → List Bool,
      ComputableInPolyTime evaluate (encProd encBits encBits) encBits ∧
      ∀ i a, a ∈ supported i → ∀ fuel, bound i a ≤ fuel →
        (ProbComp.eval (program a)).map encOut =
          (BitString.uniformList fuel).map fun coins => evaluate (coins, encIn a) := by
  obtain ⟨T, ⟨k, State, hfinite, machine, hmachine⟩, hT⟩ := h
  refine ⟨fun (coins, input) => machine.runClosedCoins coins input,
    machine.computableInPolyTime_runClosedCoins, ?_⟩
  intro i a ha fuel hfuel
  obtain ⟨hout, hhalt⟩ := hmachine a
  rw [← machine.eval_runClosed_eq_map_coins]
  exact hout.trans (machine.eval_runClosed_eq_of_halted _ ((hT i a ha).trans hfuel) hhalt).symm

/-- The encoded output of a deterministic supported-time algorithm is recovered by using
the saved-coin port as a unary clock. Only the length of this port affects the result. -/
theorem detTimedOn_exists_replay {ι α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {f : α → β} {supported : ι → Set α} {bound : ι → α → ℕ}
    (h : DetTimedOn encIn encOut f supported bound) :
    ∃ evaluate : List Bool × List Bool → List Bool,
      ComputableInPolyTime evaluate (encProd encBits encBits) encBits ∧
      ∀ i a, a ∈ supported i → ∀ coins : List Bool, bound i a ≤ coins.length →
        evaluate (coins, encIn a) = encOut (f a) := by
  obtain ⟨T, s, ⟨k, State, hfinite, machine, hmachine⟩, hT⟩ := h
  let _ : Finite State := hfinite
  let replay : Turing.MultiTapePTM k Bool State := Turing.MultiTapePTM.ofDeterministic machine
  refine ⟨fun (coins, input) => replay.runClosedCoins coins input,
    replay.computableInPolyTime_runClosedCoins, ?_⟩
  intro i a ha coins hcoins
  change replay.runClosedCoins coins (encIn a) = encOut (f a)
  rw [Turing.MultiTapePTM.runClosedCoins_ofDeterministic]
  exact ((hmachine a).runFrom_of_le ((hT i a ha).trans hcoins)).2

/-- Act replay with a polynomial-length random tape, for every supported description
and raw actor and point word of the prescribed widths. -/
theorem actionFamily_act_replay (F : ActionFamily) :
    ∃ (P : Polynomial ℕ) (evaluate : List Bool × List Bool → List Bool),
      ComputableInPolyTime evaluate (encProd encBits encBits) encBits ∧
      ∀ b pp actor point, F.ValidWord b pp → actor.length = b → point.length = F.pointBits b →
        ∀ fuel, P.eval b ≤ fuel →
          ProbComp.eval (F.act (pp, actor, point)) =
            (BitString.uniformList fuel).map fun seed => evaluate (seed, encActInput (pp, actor, point)) := by
  obtain ⟨P, hP⟩ := F.actTime
  obtain ⟨evaluate, heval, h⟩ := timedOn_exists_replay hP
  refine ⟨P, evaluate, heval, fun b pp actor point hp ha hx fuel hfuel => ?_⟩
  have h' := h b (pp, actor, point) ⟨hp, ha, hx⟩ fuel hfuel
  change (ProbComp.eval (F.act (pp, actor, point))).map id = _ at h'
  simpa only [PMF.map_id] using h'

/-- Inspect replay on supported descriptions, using any unary clock of sufficient length. -/
theorem actionFamily_inspect_replay (F : ActionFamily) :
    ∃ (P : Polynomial ℕ) (evaluate : List Bool × List Bool → List Bool),
      ComputableInPolyTime evaluate (encProd encBits encBits) encBits ∧
      ∀ b pp, F.ValidWord b pp → ∀ clock : List Bool, P.eval b ≤ clock.length →
        evaluate (clock, pp) = encSilentOption DescriptionHeader.enc (F.inspect pp) := by
  obtain ⟨P, hP⟩ := F.inspectTime
  obtain ⟨evaluate, heval, h⟩ := detTimedOn_exists_replay hP
  exact ⟨P, evaluate, heval, fun b pp hp clock hc => h b pp hp clock hc⟩

end LevelledHE.Lib.GSetup
end
