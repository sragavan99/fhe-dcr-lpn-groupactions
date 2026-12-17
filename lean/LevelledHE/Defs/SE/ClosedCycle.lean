module

public import LevelledHE.Defs.SE.Closed
public import LevelledHE.Defs.SE.Cycle
public import LevelledHE.Lib.Main.Width

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Crypto Cslib.Probability

/-- The setup distance, including a prime collision, plus `J+1` capped range draws. -/
noncomputable def keyCycleSamplingError (P : PrimeSampler) (p : SchemeParams) : ℝ :=
  setupError P p.t + (p.J + 1 : ℕ) * (2 : ℝ) ^ (-((p.t : ℝ) ^ 2))

/-- The ordinary input width with the public and evaluation keys both present. -/
def closedViewWidth (t J : ℕ) : ℕ := 2 + 32 * t + 8 * t * J

/-- The ordinary and dummy capped views have the same input width. -/
def closedViewWord (t J : ℕ) (keys : ClosedKeys) (challenge : List Bool) : List Bool :=
  Lib.Main.padWord (closedViewWidth t J) (keys.pk ++ keys.evk ++ challenge)

/-- The fixed-width capped `(pk,evk,c*)` law of `lem:se-cycle-game`. -/
noncomputable def closedINDCPALaw (P : PrimeSampler) (lam : ℕ) (b : Bool) : PMF (List Bool) := ProbComp.eval do
  let keys ← closedKeyGen P lam
  let challenge ← (freshEnc lam keys.pk b).run
  if paramsTestsPass lam then
    let p := params lam
    pure (closedViewWord p.t p.J keys challenge)
  else pure (keys.pk ++ keys.evk ++ challenge)

/-- KeyGen of `prop:se-acyclic-part`, with the same exponent and no table draws. -/
noncomputable def acyclicKeyGen (P : PrimeSampler) (lam : ℕ) : ProbComp (List Bool × List Bool) :=
  if paramsTestsPass lam then do
    let p := params lam
    match ← drawClosedSecret P p.t p.ell with
    | none => pure ([false], [false])
    | some (pub, x) => pure (publicKeyWord p.t pub, secretKeyWord p.t p.ell pub.N x)
  else pure ([], [])

/-- A capped table-free view of ordinary width, including its public flag. -/
def acyclicViewWord (t : ℕ) (pk challenge : List Bool) : List Bool :=
  Lib.Main.padWord (1 + 20 * t) (pk ++ challenge)

/-- The table-free capped IND-CPA word. Pad a passing dummy view to the ordinary input width. -/
noncomputable def acyclicINDCPALaw (P : PrimeSampler) (lam : ℕ) (b : Bool) : PMF (List Bool) := ProbComp.eval do
  let (pk, _) ← acyclicKeyGen P lam
  let challenge ← (freshEnc lam pk b).run
  if paramsTestsPass lam then pure (acyclicViewWord (params lam).t pk challenge)
  else pure (pk ++ challenge)

end LevelledHE.SE

end
