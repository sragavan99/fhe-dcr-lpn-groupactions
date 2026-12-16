module

public import LevelledHE.Defs.Amend.ChainHybrid

/-! Chain order, the two replacements, the cut endpoint and the view encoding. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend

open Cslib Turing.MultiTapeTM

private def chainToy : View :=
  ⟨.modulus 15, .key ⟨[15, 77], [[35]], [[1, 3]],
    [[⟨15, 35, [[[1]], [[2]]], [[1], [2]], [3, 6]⟩]]⟩, [true]⟩

example : chainPositions 1 1 1 1 [3, 5] =
    [.challenge, .keyBit 0 0, .keyBit 0 1, .keyBit 0 2, .keyBit 0 3,
      .masked 0 0 0 3, .masked 0 0 1 5, .monomial 0 0 0] := rfl

-- The field is part of the position of a masked exponent.
example : (.masked 0 0 0 3 : ChainPosition) ≠ .masked 0 0 0 5 := by decide

-- A transition's first replaceable value is its first masked exponent.
example : (chainPositions 0 1 1 1 [3, 5]).getD 1 .challenge ≠ .monomial 0 0 0 := by decide

example : (chainToy.setChainCiphertext 1 .challenge 3).challenge =
    [true, true, false, false] := rfl

-- Replacing the second encrypted key bit leaves the first one in place.
example : (match (chainToy.setChainCiphertext 1 (.keyBit 0 1) 9).evk with
    | .key ek => (ek.keyBits.getD 0 []).getD 0 0
    | _ => 0) ≠ 9 := by decide

example : (match (chainToy.setChainMask 0 0 1 [[8]] [9]).evk with
    | .key ek => let data := (ek.transitions.getD 0 []).getD 0 default; (data.A, data.y)
    | _ => ([], [])) = ([[[1]], [[8]]], [[1], [9]]) := rfl

-- Inserting the second matrix leaves the first one in place.
example : (match (chainToy.setChainMask 0 0 1 [[8]] [9]).evk with
    | .key ek => ((ek.transitions.getD 0 []).getD 0 default).A.getD 0 []
    | _ => []) ≠ [[8]] := by decide

example : replaceChainValue 1 (.keyBit 0 1) chainToy =
    (drawUnit 1 35).exactEval.map (chainToy.setChainCiphertext 1 (.keyBit 0 1)) := rfl

-- The challenge is redrawn at the first boundary modulus.
example : replaceChainValue 1 .challenge chainToy =
    (drawUnit 1 15).exactEval.map (chainToy.setChainCiphertext 1 .challenge) := rfl

-- The monomial ciphertext is redrawn at the transition's target modulus.
example : replaceChainValue 1 (.monomial 0 0 0) chainToy =
    (drawUnit 1 35).exactEval.map (chainToy.setChainCiphertext 1 (.monomial 0 0 0)) := rfl

-- Redrawing the second masked exponent preserves its original matrix.
example : ∀ v ∈ (replaceChainValue 1 (.masked 0 0 1 5) chainToy).support,
    (match v.evk with
    | .key ek => ((ek.transitions.getD 0 []).getD 0 default).A.getD 1 []
    | _ => []) ≠ [] := by
  intro v hv
  simp only [replaceChainValue, chainToy, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨y, _, rfl⟩
  change ([[2]] : List (List ℕ)) ≠ []
  decide

example : chainSuffixLaw 1 [] 0 (PMF.pure chainToy) = PMF.pure chainToy := rfl

-- Cut zero redraws the challenge, so the new word has the scheme's fixed width.
example : ∀ v ∈ (chainSuffixLaw 1 [.challenge] 0 (PMF.pure chainToy)).support,
    v.challenge.length = 4 := by
  intro v hv
  change v ∈ ((PMF.pure chainToy).bind (replaceChainValue 1 .challenge)).support at hv
  simp only [PMF.pure_bind, replaceChainValue, chainToy, PMF.mem_support_map_iff] at hv
  rcases hv with ⟨c, _, rfl⟩
  simp [View.setChainCiphertext, writeBits]

-- Keeping the challenge preserves its original word.
example : ∀ v ∈ (chainSuffixLaw 1 [.challenge] 1 (PMF.pure chainToy)).support,
    v.challenge.length ≠ 4 := by
  intro v hv
  have hv' : v ∈ (PMF.pure chainToy).support := hv
  rw [PMF.mem_support_pure_iff] at hv'
  subst v
  decide

example : encChainView chainToy =
    encProd encBits encBits (encPublicPart (chainToy.pk, chainToy.evk), [true]) := rfl

-- Distinct challenges remain distinguishable as words under the same public data.
example : encChainView chainToy ≠ encChainView { chainToy with challenge := [false] } := by
  intro h
  have hPair := (encProd encBits encBits).injective h
  have hBit := congrArg Prod.snd hPair
  cases hBit

end LevelledHE.Sanity.Amend

end
