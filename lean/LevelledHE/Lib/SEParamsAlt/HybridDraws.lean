module

public import LevelledHE.Lib.SEParamsAlt.HybridProducts
public import LevelledHE.Lib.SESecurity.SimulatorWord

@[expose] public section

namespace LevelledHE.Lib.SEParamsAlt

open SE Cslib Cslib.Probability Lib.SESecurity

abbrev RangeTriple := ℕ × ℕ × ℕ

def targetPosition (S : SimulatorContext) : Fin (S.p.U S.L) :=
  ⟨S.j - 1, by have := S.j_le; have := S.j_pos; omega⟩

def targetExponent (S : SimulatorContext) : Fin (S.p.M S.L) := ⟨S.targetKey, S.targetKey_lt⟩

def position (S : SimulatorContext) (i : Fin (S.p.U S.L)) : ChainPosition :=
  S.positions.getD i.val .challenge

private theorem keyIndex_succ {J M i : ℕ} (hi : i < (M - 1) * J) :
    ((chainPositions J M).getD (i + 1) .challenge).keyIndex = i / J + 1 := by
  have hJ : 0 < J := by by_contra! h; simp [show J = 0 by omega] at hi
  have hrow : i / J < M - 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hcol : i % J < J := Nat.mod_lt _ hJ
  have hidx : (i / J) * J + i % J = i := by simpa only [Nat.mul_comm] using Nat.div_add_mod i J
  let row (k : ℕ) : List ChainPosition := (List.range J).map (.table k)
  have hGet := List.getElem?_flatMap_mul_add (List.range (M - 1)) row J
    (fun _ _ => by simp [row]) (i := i / J) (j := i % J) (by simpa using hrow) hcol
  have hGet' : ((List.range (M - 1)).flatMap row)[i]? = some (.table (i / J) (i % J)) := by
    rw [hidx, List.getElem_range] at hGet
    have hcol' : i % J < (List.range J).length := by simpa only [List.length_range] using hcol
    simpa only [row, List.getElem?_map, List.getElem?_eq_getElem hcol', List.getElem_range,
      Option.map_some] using hGet
  simp only [chainPositions, List.getD_cons_succ]
  change (((List.range (M - 1)).flatMap row).getD i .challenge).keyIndex = _
  rw [List.getD, hGet']
  rfl

/-- In chain order the key indices cannot decrease. -/
theorem position_keyIndex_mono (S : SimulatorContext) :
    Monotone (fun i => (position S i).keyIndex) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  change i.val ≤ j.val at hij
  generalize hi' : i.val = a at hi hij
  generalize hj' : j.val = b at hj hij
  simp only [position, SimulatorContext.positions, hi', hj']
  change a < 1 + (S.p.M S.L - 1) * S.p.J at hi
  change b < 1 + (S.p.M S.L - 1) * S.p.J at hj
  cases a with
  | zero => simp [chainPositions, ChainPosition.keyIndex]
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      rw [keyIndex_succ (by omega), keyIndex_succ (by omega)]
      exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) _

theorem position_keyIndex_lt (S : SimulatorContext) (i : Fin (S.p.U S.L)) :
    (position S i).keyIndex < S.p.M S.L := by
  have hlen : S.positions.length = S.p.U S.L := length_chainPositions _ _
  have hi : i.val < S.positions.length := by rw [hlen]; exact i.isLt
  unfold position
  rw [List.getD_eq_getElem _ _ hi]
  exact keyIndex_lt_of_mem_chainPositions (by unfold SchemeParams.M; omega) (List.getElem_mem hi)

/-- Honest plaintexts in the prefix through the target do not use the target exponent. -/
theorem plaintext_fill_target (S : SimulatorContext) (N : ℕ) (i : Fin (S.p.U S.L))
    (hi : i ≤ targetPosition S) (x y : ℕ) (rest : Fin (S.p.M S.L - 1) → ℕ) :
    (position S i).plaintext (SE.dictionaryList S.p.toTransitionParams) N S.b
        (List.ofFn (fillCoordinate (targetExponent S) x rest)) =
      (position S i).plaintext (SE.dictionaryList S.p.toTransitionParams) N S.b
        (List.ofFn (fillCoordinate (targetExponent S) y rest)) := by
  have hm := position_keyIndex_mono S hi
  have hbound := position_keyIndex_lt S i
  change (position S i).keyIndex ≤ S.targetKey at hm
  cases hp : position S i with
  | challenge => rfl
  | table source row =>
    simp only [hp, ChainPosition.keyIndex] at hm hbound
    let k : Fin (S.p.M S.L) := ⟨source, by omega⟩
    have hne : k ≠ targetExponent S := fun he => by
      have h := congrArg Fin.val he
      change source = S.targetKey at h
      omega
    obtain ⟨u, hu⟩ := exists_skipCoordinate hne
    change SE.monomialValue ((List.ofFn (fillCoordinate (targetExponent S) x rest)).getD k.val 0)
        ((SE.dictionaryList S.p.toTransitionParams).getD row ∅) =
      SE.monomialValue ((List.ofFn (fillCoordinate (targetExponent S) y rest)).getD k.val 0)
        ((SE.dictionaryList S.p.toTransitionParams).getD row ∅)
    simp only [List.getD_ofFn, ← hu, fillCoordinate_skipCoordinate]

/-- The three independently sampled residues available at a nontarget position. -/
noncomputable def rangeTripleLaw (below : ℕ → PMF ℕ) (N : ℕ) : PMF RangeTriple :=
  (below (N ^ 2)).bind fun r => (below (N ^ 2)).bind fun s => (below N).map fun a => (r, s, a)

def pairFromDraw (S : SimulatorContext) (cut N g : ℕ) (x h : List ℕ)
    (i : Fin (S.p.U S.L)) (r : RangeTriple) : Pair :=
  let pos := position S i
  if i.val < cut then
    encryptPair N g (h.getD pos.keyIndex 0)
      (pos.plaintext (SE.dictionaryList S.p.toTransitionParams) N S.b x) r.1
  else seddhRandomPairAt N g r.1 r.2.1 r.2.2

def shiftPair (N μ : ℕ) (ab : Pair) : Pair :=
  (ab.1, ((ab.2 : ZMod (N ^ 2)) * (1 + (N : ZMod (N ^ 2))) ^ μ).val)

def encodeChain (S : SimulatorContext) (N g : ℕ) (h : Fin (S.p.M S.L) → ℕ)
    (pairs : Fin (S.p.U S.L) → Pair) : List Bool :=
  encLevelledView (levelledViewWidth S.p S.L)
    (assembleChainView S.p S.L N g (List.ofFn h) (List.ofFn pairs))

def stepTargetPlaintext (S : SimulatorContext) (N : ℕ) (rest : Fin (S.p.M S.L - 1) → ℕ) : ℕ :=
  let x := List.ofFn (fillCoordinate (targetExponent S) 0 rest)
  (position S (targetPosition S)).plaintext (SE.dictionaryList S.p.toTransitionParams) N S.b x

/-- The simulator output with a specified final pair in the distinguished slot. -/
def chainStepWithPair (S : SimulatorContext) (N g h : ℕ) (ab : Pair)
    (rest : Fin (S.p.M S.L - 1) → ℕ) (ranges : Fin (S.p.U S.L - 1) → RangeTriple) : List Bool :=
  let x := List.ofFn (fillCoordinate (targetExponent S) 0 rest)
  let powers := fillCoordinate (targetExponent S) h (fun i => publicPower N g (rest i))
  let pairs := fillCoordinate (targetPosition S) ab fun i =>
    pairFromDraw S (S.j - 1) N g x (List.ofFn powers) (skipCoordinate (targetPosition S) i) (ranges i)
  encodeChain S N g powers pairs

/-- The simulator output once the tape is decoded into its independent draws. -/
def chainStepFromDraws (S : SimulatorContext) (N g h : ℕ) (ab : Pair)
    (rest : Fin (S.p.M S.L - 1) → ℕ) (ranges : Fin (S.p.U S.L - 1) → RangeTriple) : List Bool :=
  chainStepWithPair S N g h (shiftPair N (stepTargetPlaintext S N rest) ab) rest ranges

/-- The hybrid's deterministic output from full tuples of exponents and residues. -/
def hybridWord (S : SimulatorContext) (cut N g : ℕ) (x : Fin (S.p.M S.L) → ℕ)
    (r : Fin (S.p.U S.L) → RangeTriple) : List Bool :=
  let h := fun i => publicPower N g (x i)
  encodeChain S N g h (fun i => pairFromDraw S cut N g (List.ofFn x) (List.ofFn h) i (r i))

/-- The target takes its own draw, and the other positions agree with the simulator. -/
theorem hybridWord_eq_with_pair (S : SimulatorContext) (z : Bool) (N g x : ℕ)
    (rest : Fin (S.p.M S.L - 1) → ℕ) (r : RangeTriple)
    (ranges : Fin (S.p.U S.L - 1) → RangeTriple) :
    hybridWord S (if z then S.j - 1 else S.j) N g (fillCoordinate (targetExponent S) x rest)
        (fillCoordinate (targetPosition S) r ranges) =
      chainStepWithPair S N g (publicPower N g x)
        (if z then seddhRandomPairAt N g r.1 r.2.1 r.2.2 else
          encryptPair N g (publicPower N g x) (stepTargetPlaintext S N rest) r.1) rest ranges := by
  let k := targetExponent S
  let j := targetPosition S
  let powers := fillCoordinate k (publicPower N g x) (fun u => publicPower N g (rest u))
  have hPower : (fun i => publicPower N g (fillCoordinate k x rest i)) = powers := by
    funext i
    by_cases hi : i = k
    · subst i
      simp only [powers, fillCoordinate_self]
    · obtain ⟨u, rfl⟩ := exists_skipCoordinate hi
      simp only [powers, fillCoordinate_skipCoordinate]
  have hkey : (position S j).keyIndex = k.val := rfl
  have hpowerAt : (List.ofFn powers).getD (position S j).keyIndex 0 = publicPower N g x := by
    rw [hkey, List.getD_ofFn]
    exact fillCoordinate_self ..
  have hj : j.val = S.j - 1 := rfl
  have hpos := S.j_pos
  simp only [hybridWord, chainStepWithPair]
  rw [show (fun i => publicPower N g (fillCoordinate (targetExponent S) x rest i)) = powers from hPower]
  change encodeChain S N g powers _ = encodeChain S N g powers _
  apply congrArg (encodeChain S N g powers)
  funext i
  dsimp only [j, powers, k] at hpowerAt hj ⊢
  by_cases hi : i = targetPosition S
  · subst i
    simp only [fillCoordinate_self, pairFromDraw, hpowerAt,
      plaintext_fill_target S N (targetPosition S) le_rfl x 0 rest]
    cases z <;> simp [stepTargetPlaintext, hj, show S.j - 1 < S.j by omega]
  · obtain ⟨u, rfl⟩ := exists_skipCoordinate hi
    simp only [fillCoordinate_skipCoordinate, pairFromDraw]
    by_cases hcut : (skipCoordinate (targetPosition S) u).val < S.j - 1
    · have hpre : skipCoordinate (targetPosition S) u ≤ targetPosition S := by
        change (skipCoordinate (targetPosition S) u).val ≤ (targetPosition S).val
        omega
      have hp := plaintext_fill_target S N _ hpre x 0 rest
      cases z <;> simp [hcut, hp, show (skipCoordinate (targetPosition S) u).val < S.j by omega]
    · have hne := skipCoordinate_ne (targetPosition S) u
      have hne' : (skipCoordinate (targetPosition S) u).val ≠ (targetPosition S).val :=
        fun h => hne (Fin.ext h)
      have hgt : ¬ (skipCoordinate (targetPosition S) u).val < S.j := by omega
      cases z <;> simp [hcut, hgt]

end LevelledHE.Lib.SEParamsAlt

end
