module

public import LevelledHE.Defs.Levelled
public import LevelledHE.Defs.SE.Assumptions
public import LevelledHE.Defs.SE.Transition

@[expose] public section

namespace LevelledHE.SE

open Cslib

/-- The three residues common to the public key and the first part of the closed evaluation key. -/
structure PublicData where
  N : ℕ
  g : ℕ
  h : ℕ
  deriving Inhabited, DecidableEq

/-- The public residue fields in paper order, in blocks of `4t` little-endian bits. -/
def publicResiduesWord (t : ℕ) (key : PublicData) : List Bool :=
  writeBits (4 * t) key.N ++ writeBits (4 * t) key.g ++ writeBits (4 * t) key.h

/-- The ordinary public key in `cons:se-levelled` and `cons:se-closed`. -/
def publicKeyWord (t : ℕ) (key : PublicData) : List Bool := true :: publicResiduesWord t key

/-- Check the ordinary flag and exact word length by inspecting one extra bit. -/
def ordinaryKeyHeader (width : ℕ) (word : List Bool) : Bool :=
  word.headD false && ((word.take (width + 1)).length == width)

/-- Read the ordinary public key. Its residue fields are used modulo `N²`. -/
def readPublicKey (π : TransitionParams) (word : List Bool) : Option PublicData :=
  let width := 4 * π.t
  if ordinaryKeyHeader (1 + 3 * width) word then
    let fields := word.drop 1
    let N := natOfBits (fields.take width)
    if IsKeyModulus π N then
      some ⟨N, natOfBits ((fields.drop width).take width) % N ^ 2,
        natOfBits ((fields.drop (2 * width)).take width) % N ^ 2⟩
    else none
  else none

/-- Encode the ordinary secret key `(1,N,x)`. In the levelled scheme, KeyGen writes the final
exponent for Dec. Eval gets its key from the separate public evaluation word. -/
def secretKeyWord (t ell N x : ℕ) : List Bool := true :: (writeBits (4 * t) N ++ writeBits ell x)

/-- Read the ordinary secret key in `(N,x)` order. -/
def readSecretKey (π : TransitionParams) (word : List Bool) : Option (ℕ × ℕ) :=
  let width := 4 * π.t
  if ordinaryKeyHeader (1 + width + π.ell) word then
    let fields := word.drop 1
    let N := natOfBits (fields.take width)
    if IsKeyModulus π N then some (N, natOfBits (fields.drop width)) else none
  else none

/-- Read a fixed number of raw pair blocks from the word prefix. -/
def readPairArray (t n : ℕ) (word : List Bool) : List Pair :=
  (List.range n).map fun i => pairOfWord t (word.drop (8 * t * i))

/-- Sample the shared modulus and base. An exhausted prime draw or a collision gives
the dummy case. The unit sampler keeps its fallback seed. -/
noncomputable def drawModulusAndBase (P : PrimeSampler) (t : ℕ) : ProbComp (Option (ℕ × ℕ)) :=
  (Option.map fun (N, gamma) => (N, baseFromSeed N gamma)) <$> drawSetup P t

/-- Fresh encryption when the tests pass. On a malformed key return the dummy ciphertext. -/
noncomputable def freshEncAt (π : TransitionParams) (pk : List Bool) (b : Bool) :
    DrawComp (List Bool) :=
  match readPublicKey π pk with
  | none => pure (List.replicate (8 * π.t) false)
  | some key =>
    let μ := (key.N / 2) * b.toNat
    pairWord π.t <$> drawPair π.t key.N key.g key.h (μ : ℤ)

/-- The common fresh Enc of `cons:se-levelled` and `cons:se-closed`. -/
noncomputable def freshEnc (lam : ℕ) (pk : List Bool) (b : Bool) : DrawComp (List Bool) :=
  if paramsTestsPass lam then freshEncAt (params lam).toTransitionParams pk b else pure [b]

end LevelledHE.SE

end
