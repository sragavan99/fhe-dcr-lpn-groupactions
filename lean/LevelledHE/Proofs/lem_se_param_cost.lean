module

public import LevelledHE.Statements.lem_se_param_cost
public import LevelledHE.Lib.SECircuit.ParamTable
import LevelledHE.Lib.Efficiency.Timing
import LevelledHE.Lib.Params.Growth

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Encoding Turing.MultiTapeTM
open Lib.SECircuit Lib.Efficiency

theorem lem_se_param_cost : Statements.lem_se_param_cost := by
  have hlen : ∃ s : Polynomial ℕ, ∀ i : Unit, ∀ v ∈ (Set.univ : Set ℕ),
      (encUnary v).length ≤ s.eval v :=
    ⟨Polynomial.X, fun _ _ _ => by simp [encUnary_apply]⟩
  obtain ⟨m, hm⟩ := parameterMagnitudes_bounded
  obtain ⟨t, ht⟩ := detTimedOn_of_polyTime paramTable_polytime hlen
  obtain ⟨g, hg⟩ := detTimedOn_of_polyTime primeLogTables_polytime hlen
  let q := m + t + g
  have hm' (v : ℕ) : m.eval v ≤ q.eval v := by
    simp only [q, Polynomial.eval_add]
    omega
  have ht' (v : ℕ) : t.eval v ≤ q.eval v := by
    simp only [q, Polynomial.eval_add]
    omega
  have hg' (v : ℕ) : g.eval v ≤ q.eval v := by
    simp only [q, Polynomial.eval_add]
    omega
  refine ⟨q, ?_, detTimedOn_mono ht (fun _ => ht'), detTimedOn_mono hg (fun _ => hg')⟩
  intro lam
  obtain ⟨hnum, hfield, hlog⟩ := hm (logLam lam)
  refine ⟨fun n hn => (hnum n hn).trans (hm' _), ?_, hlog.trans (hm' _), ?_⟩
  · intro r hr
    exact ⟨(hfield r hr).1.trans (hm' _), (hfield r hr).2.trans (hm' _)⟩
  · intro L
    have hpos : 1 ≤ 4096 * (L + logLam lam ^ 2 + 1) :=
      Nat.mul_pos (by decide) (Nat.succ_pos _)
    simpa only [nuL, SE.params, SE.paramsAtV, ← Nat.mul_assoc] using
      Lib.Params.pow_clog_le_two_mul hpos

end LevelledHE

end
