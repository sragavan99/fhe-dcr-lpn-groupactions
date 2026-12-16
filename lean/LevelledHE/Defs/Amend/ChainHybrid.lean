module

public import LevelledHE.Defs.Chain
public import LevelledHE.Defs.LevelledMachines

/-! The ordered values of the chain and the exact uniform replacements of its suffix. -/

@[expose] public section

namespace LevelledHE

open Cslib Turing.MultiTapeTM

/-- A replaceable value in the view, named by its position in the chain of `lem:chain`.
All indices are zero-based. A masked exponent carries its field as well as its key index. -/
inductive ChainPosition where
  | challenge
  | keyBit (layer bit : ℕ)
  | masked (layer transition fieldIndex prime : ℕ)
  | monomial (layer transition monomialIndex : ℕ)
  deriving DecidableEq

/-- All replaceable positions in the paper's chain order. The challenge is first. In each layer
the encrypted key bits come first, and each transition lists its masked exponents followed by
its encrypted monomials. The inputs are the prime bit width, the number of transitions per
layer, the dictionary size, the depth bound and the ordered fields. -/
def chainPositions (t shifts J L : ℕ) (fields : List ℕ) : List ChainPosition :=
  .challenge :: (List.range L).flatMap fun i =>
    ((List.range (4 * t)).map (ChainPosition.keyBit i)) ++
    (List.range shifts).flatMap fun h =>
      (fields.zipIdx.map fun (r, j) => .masked i h j r) ++
        ((List.range J).map (ChainPosition.monomial i h))

/-- Replace just the named ciphertext. The challenge uses the scheme's fixed-width word,
and the ciphertexts inside the evaluation key are stored as residues. -/
def View.setChainCiphertext (v : View) (t : ℕ) (s : ChainPosition) (c : ℕ) : View :=
  match v.evk, s with
  | .key _, .challenge => { v with challenge := writeBits (4 * t) c }
  | .key ek, .keyBit i j =>
    { v with evk := .key { ek with keyBits := ek.keyBits.modify i fun row => row.set j c } }
  | .key ek, .monomial i h j =>
    let transitions := ek.transitions.modify i fun layer =>
      layer.modify h fun d => { d with monomials := d.monomials.set j c }
    { v with evk := .key { ek with transitions := transitions } }
  | _, _ => v

/-- Replace just the matrix and masked exponent for one transition field, keeping all
other components of the view. -/
def View.setChainMask (v : View) (i h j : ℕ) (A : List (List ℕ)) (y : List ℕ) : View :=
  match v.evk with
  | .key ek =>
    let transitions := ek.transitions.modify i fun layer =>
      layer.modify h fun d => { d with A := d.A.set j A, y := d.y.set j y }
    { v with evk := .key { ek with transitions := transitions } }
  | _ => v

/-- Replace one chain value by an exact independent uniform draw from its range.
Ciphertexts are redrawn under their own moduli. At a masked-exponent position only the vector
is redrawn, and its matrix remains the one in the input view. -/
noncomputable def replaceChainValue (t : ℕ) (s : ChainPosition) (v : View) : PMF View :=
  match v.evk with
  | .key ek =>
    match s with
    | .challenge =>
      (drawUnit t (ek.boundary.getD 0 0)).exactEval.map (v.setChainCiphertext t s)
    | .keyBit i _ =>
      let N := (ek.inner.getD i []).getD 0 (ek.boundary.getD (i + 1) 0)
      (drawUnit t N).exactEval.map (v.setChainCiphertext t s)
    | .masked i h j r =>
      let A := ((ek.transitions.getD i []).getD h default).A.getD j []
      ((List.range (4 * t)).mapM fun _ => drawField t r).exactEval.map (v.setChainMask i h j A)
    | .monomial i h _ =>
      let N := ((ek.transitions.getD i []).getD h default).N'
      (drawUnit t N).exactEval.map (v.setChainCiphertext t s)
  | _ => PMF.pure v

/-- Keep the first `cut` values of the input law and replace the subsequent values.
Applied to the exact law of `LevelledSetup.chainView` with the positions of `chainPositions`,
this is the paper's hybrid at the cut. -/
noncomputable def chainSuffixLaw (t : ℕ) (positions : List ChainPosition) (cut : ℕ)
    (law : PMF View) : PMF View :=
  (positions.drop cut).foldl (fun p s => p.bind (replaceChainValue t s)) law

/-- The public key and evaluation key, followed by the challenge in the IND-CPA view
encoding. -/
def encChainView (v : View) : List Bool :=
  encProd encBits encBits (encPublicPart (v.pk, v.evk), v.challenge)

end LevelledHE

end
