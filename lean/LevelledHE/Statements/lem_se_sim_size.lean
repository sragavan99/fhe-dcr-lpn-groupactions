module

public import LevelledHE.Defs.SE.ChainSimulator

@[expose] public section

namespace LevelledHE.Statements

open LevelledHE.SE

/-- `lem:se-sim-size`, short-exponent write-up s10_security.tex at a7d4e8d8.
Use Appendix B's NAND circuit type on `w = 16t` bits. Addition includes its carry and
subtraction returns the signed `w+1`-bit two's-complement difference. For modular products
and powers, `0 < N < 2^(4t)` ensures `N⁴ < 2^w`. The interval sampler
receives `m-1` on `w` bits so the endpoint `m = 2^w` is included. Its tape-fixed computation
is exactly the capped retry with fallback zero. -/
def lem_se_sim_size : Prop :=
  ∀ t : ℕ, 0 < t →
    let w := simWordWidth t
    (∃ (add sub : NandCircuit (w + w) (w + 1)) (compare : NandCircuit (w + w) 1)
        (choose : NandCircuit (w + (w + 1)) w),
      add.size < 2 ^ 8 * w ∧ sub.size < 2 ^ 8 * w ∧
      compare.size < 2 ^ 8 * w ∧ choose.size < 2 ^ 8 * w ∧
      ∀ x y : ℕ, x < 2 ^ w → y < 2 ^ w →
        let input := Fin.append (bitsOf w x) (bitsOf w y)
        add.eval input = bitsOf (w + 1) (x + y) ∧
        sub.eval input = bitsOf (w + 1) (x + 2 ^ (w + 1) - y) ∧
        compare.eval input 0 = decide (x < y) ∧
        ∀ b : Bool, choose.eval (Fin.append (bitsOf w x) (Fin.append (bitsOf w y) (fun _ => b))) =
          bitsOf w (if b then y else x)) ∧
    (∀ square : Bool, ∃ mulMod : NandCircuit (w + (w + w)) w,
      mulMod.size ≤ 2 ^ 12 * w ^ 2 ∧
      ∀ N x y : ℕ, let m := if square then N ^ 2 else N
        0 < N → N < 2 ^ (4 * t) → x < m → y < m →
        mulMod.eval (Fin.append (bitsOf w N) (Fin.append (bitsOf w x) (bitsOf w y))) =
          bitsOf w (x * y % m)) ∧
    (∃ powMod : NandCircuit (w + (w + w)) w,
      powMod.size < 2 ^ 16 * w ^ 3 ∧
      ∀ N x e : ℕ, 0 < N → N < 2 ^ (4 * t) → x < N ^ 2 → e < 2 ^ w →
        powMod.eval (Fin.append (bitsOf w N) (Fin.append (bitsOf w x) (bitsOf w e))) =
          bitsOf w (x ^ e % N ^ 2)) ∧
    ∃ range : NandCircuit (w + cappedRangeCoinCount t) w,
      range.size < 2 ^ 14 * w ^ 3 ∧
      ∀ m : ℕ, 0 < m → m ≤ 2 ^ w → ∀ coins : Fin (cappedRangeCoinCount t) → Bool,
        range.eval (Fin.append (bitsOf w (m - 1)) coins) =
          bitsOf w (cappedRangeWithCoins t m (List.ofFn coins))

end LevelledHE.Statements

end
