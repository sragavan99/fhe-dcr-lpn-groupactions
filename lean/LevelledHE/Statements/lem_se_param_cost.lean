module

public import LevelledHE.Defs.SE.ParamMachines

@[expose] public section

namespace LevelledHE.Statements

open Cslib Cslib.Encoding Turing.MultiTapeTM

/-- `lem:se-param-cost`, short-exponent write-up s9_levelled.tex at a7d4e8d8.
One polynomial bounds the listed parameters, the bit length of `Q`, and the machine clocks
for the depth-independent parameter and discrete-log tables at unary `v`. The dictionary
count is included in the parameter table, and the internal lane count has the explicit bound. -/
def lem_se_param_cost : Prop :=
  ∃ poly : Polynomial ℕ,
    (∀ lam : ℕ,
      let p := SE.params lam
      let bound := poly.eval p.v
      (∀ n ∈ [p.t, p.ell, p.y, p.Kstar, p.B, p.K, p.T, p.y', p.Rlist.length,
          p.f, p.Lambda, p.Gamma, p.H, p.B0, p.Xi, p.A, p.d, p.nu], n ≤ bound) ∧
      (∀ r ∈ p.Rlist, r ≤ bound ∧ p.W r ≤ bound) ∧
      Nat.log 2 p.Q + 1 ≤ bound ∧
      ∀ L, LevelledHE.nuL lam L ≤ 8192 * (L + p.v ^ 2 + 1)) ∧
    SE.ParamTableTimed poly ∧
    DetTimedOn encUnary SE.encPrimeLogTables SE.primeLogTables
      (fun _ : Unit => Set.univ) (fun _ v => poly.eval v)

end LevelledHE.Statements

end
