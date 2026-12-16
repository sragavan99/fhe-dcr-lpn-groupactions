module

public import LevelledHE.Defs.Cycle

/-! The projected game and the public-key encryption of `rem:acyclic-part`,
paper-v2 p1_cycle.tex at f625dadd. -/

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability

/-- Write `N` once, followed by the matrix and masked exponent for each field in order. -/
noncomputable def encAcyclicPublicKey (π : TransitionParams) (d : TransitionData) : List Bool :=
  encClosedTransitionData π { d with monomials := [] }

/-- One hybrid at a given modulus. Replace the first `h` masked exponents by independent field
vectors. Once `h` exceeds the number of fields, replace the challenge by an independent uniform
unit as well. The caller interprets the sampler requests using exact draws. -/
noncomputable def drawAcyclicHybrid (P : SchemeParams) (N : ℕ) (b : Bool) (h : ℕ) :
    DrawComp (List Bool) := do
  let π := P.toTransitionParams
  let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
  let fields := rList π
  let uniform ← (fields.take h).mapM fun r => (List.range (4 * P.t)).mapM fun _ => drawField P.t r
  let c ← if fields.length < h then drawUnit P.t N else drawCleanBit P.t N b
  let d : TransitionData := ⟨N, N, A, uniform ++ y.drop h, []⟩
  pure (encAcyclicPublicKey π d ++ writeBits (4 * P.t) c)

namespace LevelledSetup

variable (S : LevelledSetup)

open Classical in
/-- Draw the exact hybrid, starting from the modulus law of `asm:cycle`. Both bits give the
empty word at failed parameters. The zero-indexed hybrid is the original projected view. -/
noncomputable def acyclicGame (lam h : ℕ) (b : Bool) : PMF (List Bool) :=
  if S.Tests lam then do
    let P := S.prm lam
    let m ← dcrModulusLaw P.t
    (drawAcyclicHybrid P m.modulus b h).exactEval
  else PMF.pure []

open Classical in
/-- KeyGen of the PKE scheme with the monomials removed. The first component stores the typed
modulus for `closedEnc` alongside the full public word. The secret key is the same pair of
factors as in `cons:closed`. The clear key is empty and the dummy public word is the zero
modulus. On the ordinary branch the program draws the modulus and masked pairs of `cons:closed`. -/
noncomputable def acyclicKeyGen (lam : ℕ) : DrawComp ((PublicKey × List Bool) × SecretKey) :=
  if S.Tests lam then do
    let P := S.prm lam
    let π := P.toTransitionParams
    match ← drawModulus P.t (logLam lam) with
    | none => pure ((.modulus 0, writeBits (4 * P.t) 0), .factors 0 0)
    | some (p, q) =>
      let N := p * q
      let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
      let word := encAcyclicPublicKey π ⟨N, N, A, y, []⟩
      pure ((.modulus N, word), .factors p q)
  else pure ((.empty, []), .empty)

/-- The fixed-bit experiment of the PKE scheme, with capped sampling. Append one fresh
`closedEnc` ciphertext under the public modulus to the generated public word. -/
noncomputable def acyclicCappedGame (lam : ℕ) (b : Bool) : PMF (List Bool) :=
  ProbComp.eval (do
    let ((pk, word), _) ← (S.acyclicKeyGen lam).run
    let c ← (S.closedEnc lam pk b).run
    pure (word ++ c))

end LevelledSetup

end LevelledHE

end
