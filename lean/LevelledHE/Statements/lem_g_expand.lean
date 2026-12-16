module

public import LevelledHE.Defs.G.GateInput
public import CslibFrontier.Computability.WordRAM.Time

@[expose] public section

namespace LevelledHE.Statements

open G

/-- `lem:g-expand`, paper-v3 g_read.tex at 42f397fa. By construction `gateExpansion` lists the
distinct square-free monomials of the multilinear polynomial `𝒢` over `F₂`. They number at
most `2^W` and have degree at most `cU`. The stated congruence evaluates their half-sum at
the table-entry bits `Y(a)` given by the residue maps `𝗊(y)` for each `a < 2^b`.
The uniform word-RAM certificate returns the monomials as masks in a length-prefixed array.
A logarithmic word width accommodates the input, working tables and output. -/
def lem_g_expand : Prop :=
  (∀ (p : Grid), 1 ≤ p.b →
    ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      let expansion := gateExpansion p F left right
      (gateVariables p).Nodup ∧ (gateVariables p).length = p.W ∧
      expansion.Nodup ∧ expansion.length ≤ 2 ^ p.W ∧
      (∀ term ∈ expansion, term.Nodup ∧ term.length ≤ p.c * p.U) ∧
      (∀ (actor : ℕ) (v : GateVariable p),
        gateVariableValue left right actor v =
          ((gateLaneAt left right v.1).predicate v.2.1 v.2.2).eval actor) ∧
      ∀ (actor : ℕ), actor < 2 ^ p.b →
        let terms := expansion.countP fun term => term.all (gateVariableValue left right actor)
        ∃ winding : ℤ,
          (P2.bitNat (gateRead F left right actor) : ℚ) / 2 - (terms : ℚ) / 2 = winding) ∧
  ∃ (registers C K : ℕ) (program : Cslib.WordRAM.Program .standard registers),
    0 < C ∧ 0 < K ∧ program.IsRandFree ∧
    ∀ (p : Grid), 1 ≤ p.b →
    ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
      let input := gateExpansionInput p F left right
      let wordWidth := Cslib.WordRAM.logWidth K input.length
      Cslib.WordRAM.InputFits wordWidth input ∧
      Cslib.WordRAM.Fits wordWidth (input.length + C * 2 ^ p.W * (p.W + 1)) ∧
      let output := (gateExpansion p F left right).map gateMonomialMask
      ∀ width, wordWidth ≤ width →
      ∃ (state : Cslib.WordRAM.State registers) (steps address : ℕ),
        Cslib.WordRAM.Runs width program (.init input) state steps ∧
        Cslib.WordRAM.step width program state = .halt address ∧
        steps + 1 ≤ C * 2 ^ p.W * p.W ∧
        Cslib.WordRAM.Fits width (address + output.length) ∧
        state.data.mem address = output.length ∧
        ∀ i : Fin output.length, state.data.mem (address + 1 + i.val) = output.get i

end LevelledHE.Statements
