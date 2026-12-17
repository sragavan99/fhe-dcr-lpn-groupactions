module

public import LevelledHE.Defs.SE.KeyWords
public import Cslib.Computability.Encoding.Basic

/-! The keys and KeyGen of `cons:se-levelled`, short-exponent write-up s9_levelled.tex at a7d4e8d8. -/

@[expose] public section

namespace LevelledHE.SE

open Cslib Cslib.Encoding Cslib.Probability

/-- The ordinary evaluation key. Its public powers and transition tables share a single
modulus and base. The rows of each table are in dictionary order. -/
structure EvalKey where
  L : ℕ
  N : ℕ
  g : ℕ
  powers : List ℕ
  transitions : List (List Pair)
  deriving Inhabited, DecidableEq

/-- The length of an ordinary evaluation key, including its flag and unary depth header. -/
def evalKeyWidth (p : SchemeParams) (L : ℕ) : ℕ :=
  L + 2 + 8 * p.t + 4 * p.t * p.M L + 8 * p.t * (p.M L - 1) * p.J

/-- The paper's ordinary evaluation word: flag, unary depth, common residues, public powers
and, in transition order, the dictionary rows of the tables. -/
def evalKeyWord (t : ℕ) (key : EvalKey) : List Bool :=
  [true] ++ List.replicate key.L true ++ [false] ++
    writeBits (4 * t) key.N ++ writeBits (4 * t) key.g ++
    key.powers.flatMap (writeBits (4 * t)) ++ key.transitions.flatten.flatMap (pairWord t)

/-- Check the exact paper layout and key modulus. Every other residue field is used modulo
`N²`, including in a supplied key with nonunit residues. -/
def readEvalKey (p : SchemeParams) (word : List Bool) : Option EvalKey := do
  if !word.headD false then return ← none
  let L := (word.drop 1 |>.takeWhile id).length
  let headerTail := word.drop (L + 1)
  if headerTail.head? != some false || (word.take (evalKeyWidth p L + 1)).length != evalKeyWidth p L then
    return ← none
  let width := 4 * p.t
  let fields := headerTail.drop 1
  let N := natOfBits (fields.take width)
  if ¬ IsKeyModulus p.toTransitionParams N then return ← none
  let g := natOfBits ((fields.drop width).take width) % N ^ 2
  let powers := (List.range (p.M L)).map fun k =>
    natOfBits ((fields.drop (width * (k + 2))).take width) % N ^ 2
  let tableFields := fields.drop (width * (p.M L + 2))
  let transitions := (List.range (p.M L - 1)).map fun k =>
    (readPairArray p.t p.J (tableFields.drop (k * (8 * p.t * p.J)))).map (canonicalPair N)
  return ⟨L, N, g, powers, transitions⟩

/-- The key words of the three algorithms of `cons:se-levelled`. -/
structure LevelledKeys where
  pk : List Bool
  evk : List Bool
  sk : List Bool
  deriving DecidableEq

/-- The output of key generation when the tests fail. -/
def LevelledKeys.clear : LevelledKeys := ⟨[], [], []⟩

/-- The output on an exhausted prime draw or a collision. -/
def LevelledKeys.dummy : LevelledKeys := ⟨[false], [false], [false]⟩

/-- A successful KeyGen run, before discarding the intermediate exponents. -/
structure LevelledKeyData where
  ek : EvalKey
  exponents : List ℕ

/-- The observed keys of a successful run. Only the last exponent is in the secret word. -/
def LevelledKeyData.words (p : SchemeParams) (data : LevelledKeyData) : LevelledKeys :=
  { pk := publicKeyWord p.t ⟨data.ek.N, data.ek.g, data.ek.powers.headD 0⟩
    evk := evalKeyWord p.t data.ek
    sk := secretKeyWord p.t p.ell data.ek.N (data.exponents.getLastD 0) }

/-- The exponent and transition draws after fixing the shared modulus and base.
The capped and exact views interpret this same sequence of sampler requests. -/
noncomputable def drawLevelledKeyData (p : SchemeParams) (L N g : ℕ) :
    DrawComp LevelledKeyData := do
  let exponents ← (List.range (p.M L)).mapM fun _ => drawBits p.ell
  let powers := exponents.map (publicPower N g)
  let transitions ← (List.range (p.M L - 1)).mapM fun k =>
    TransitionData.monomials <$> drawTransition p.toTransitionParams N g
      (powers.getD (k + 1) 0) (exponents.getD k 0)
  pure ⟨⟨L, N, g, powers, transitions⟩, exponents⟩

/-- KeyGen on the passing branch. The two independent prime draws precede all other
requests. `none` represents either exhaustion or a collision. -/
noncomputable def keyGenAt (P : PrimeSampler) (p : SchemeParams) (L : ℕ) :
    ProbComp (Option LevelledKeyData) := do
  match ← drawModulusAndBase P p.t with
  | none => pure none
  | some (N, g) => some <$> (drawLevelledKeyData p L N g).run

/-- KeyGen with the clear, dummy and ordinary branches of `cons:se-levelled`. -/
noncomputable def keyGen (P : PrimeSampler) (lam L : ℕ) : ProbComp LevelledKeys :=
  if paramsTestsPass lam then
    (fun data => (data.map (LevelledKeyData.words (params lam))).getD .dummy) <$>
      keyGenAt P (params lam) L
  else pure .clear

/-- The keys of a supported ordinary run of the sampler-dependent key generator, with their
intermediate exponents available for the correctness statements. -/
def LevelledKeyData.WellFormed (P : PrimeSampler) (lam L : ℕ) (data : LevelledKeyData) : Prop :=
  SetupTests lam ∧ some data ∈ (ProbComp.eval (keyGenAt P (params lam) L)).support

/-- Append the challenge using the fresh-encryption routine shared by both interpretations. -/
noncomputable def levelledViewFromKeys (lam : ℕ) (keys : LevelledKeys) (b : Bool) :
    DrawComp (List Bool × List Bool × List Bool) :=
  (fun c => (keys.pk, keys.evk, c)) <$> freshEnc lam keys.pk b

/-- The actual IND-CPA view in paper order `(pk, evk, Enc(pk,b))`. -/
noncomputable def levelledView (P : PrimeSampler) (lam L : ℕ) (b : Bool) :
    ProbComp (List Bool × List Bool × List Bool) := do
  let keys ← keyGen P lam L
  (levelledViewFromKeys lam keys b).run

/-- The view with the joint conditioned modulus law and exact unit and range draws. -/
noncomputable def exactLevelledView (P : PrimeSampler) (lam L : ℕ) (b : Bool) :
    PMF (List Bool × List Bool × List Bool) :=
  if paramsTestsPass lam then
    let p := params lam
    (exactSetupLaw P p.t).bind fun (N, gamma) =>
      (drawLevelledKeyData p L N (baseFromSeed N gamma)).exactEval.bind fun data =>
        (levelledViewFromKeys lam (data.words p) b).exactEval
  else PMF.pure ([], [], [b])

/-- The D6 public word carries both paper key words with Part I's pair framing. -/
abbrev levelledPublicWord : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- The public and secret outputs of KeyGen for the advised chosen-message game, at the
physical depth. The secret word retains its paper width. -/
noncomputable def levelledRawKeyGenWord (P : PrimeSampler) (lam L : ℕ) :
    ProbComp (List Bool × List Bool) :=
  (fun keys => (levelledPublicWord (keys.pk, keys.evk), keys.sk)) <$> keyGen P lam L

/-- Enc with the combined public word for the advised chosen-message game. -/
noncomputable def levelledRawEncWord (lam : ℕ) (pk : List Bool) (b : Bool) : ProbComp (List Bool) :=
  DrawComp.run (freshEnc lam (undelimit pk) b)

end LevelledHE.SE

end
