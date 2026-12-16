module

public import LevelledHE.Lib.Main.Width
public import LevelledHE.Lib.Main.Translate
public import LevelledHE.Sanity.Delta

/-! The public algorithms of the D6 wrapper around the lattice and Paillier scheme. -/

@[expose] public section

namespace LevelledHE.Lib.Main

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- The typed interfaces of the three raw algorithms that require polynomial clocks. -/
structure RawClocks where
  encrypt : ℕ → PublicKey → Bool → ProbComp (List Bool)
  evaluate : ℕ → EvaluationKey → (Σ m, Circuit nandSignature m 1) → List (List Bool) →
    ProbComp (List Bool)
  decrypt : ℕ → SecretKey → List Bool → Bool

/-- A clock reaches the prescribed raw law on every supported input. Only genuine evaluation
keys use the raw evaluator in the wrapper. -/
structure RawClocks.Preserves (clocks : RawClocks) (S : LevelledSetup) : Prop where
  encrypt : ∀ L n pk b, (n, pk, b) ∈ S.EncSupported L →
    ProbComp.eval (clocks.encrypt n pk b) = ProbComp.eval (S.enc n pk b).run
  evaluate : ∀ L n ek C cs, (n, .key ek, C, cs) ∈ S.EvalSupported L →
    ProbComp.eval (clocks.evaluate n (.key ek) C cs) = ProbComp.eval (S.eval n (.key ek) C cs).run
  decrypt : ∀ L n sk c, (n, sk, c) ∈ S.DecSupported L →
    clocks.decrypt n sk c = S.dec n sk c

/-- Polynomial-time certificates on the typed input encodings, including unsupported inputs. -/
structure RawClocks.Efficient (clocks : RawClocks) : Prop where
  encrypt : IsPPTOn encEncInput encBits
    (fun a => clocks.encrypt a.1 a.2.1 a.2.2)
  evaluate : IsPPTOn encEvalInput encBits
    (fun a => clocks.evaluate a.1 a.2.1 a.2.2.1 a.2.2.2)
  decrypt : ComputableInPolyTime (fun a => clocks.decrypt a.1 a.2.1 a.2.2)
    encDecInput encBool

/-- The secret re-encoding is independent of `L`. The public word is the unchanged IND-CPA word. -/
noncomputable def keyWords (S : LevelledSetup) (n : ℕ) (keys : Keys) : List Bool × List Bool :=
  (encPublicPart (keys.pk, keys.evk), secretWord S n keys.sk)

/-- Read the evaluation key from the public word, using the empty key for malformed words. -/
noncomputable def evkOfWord (pk : List Bool) : EvaluationKey :=
  open Classical in
  if h : ∃ x, encPublicPart x = pk then (Classical.choose h).2 else .empty

/-- Pack a public constant into clean Paillier lanes with randomizer one. -/
noncomputable def constantBundle (S : LevelledSetup) (n N : ℕ) (b : Bool) : List Bool :=
  let c := 1 + N * (if b then N / 2 else 0)
  (List.replicate (S.prm n).nu c).flatMap (writeBits (4 * (S.prm n).t))

/-- The wrapper evaluates a clear circuit, a dummy key, a folded constant, or a surviving
NAND circuit. It removes the high padding before calling the one-hop evaluator. -/
noncomputable def evalBeforeNormalize (S : LevelledSetup) (clocks : RawClocks) (n : ℕ)
    (pk : List Bool) (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool)) :
    ProbComp (List Bool) :=
  open Classical in
  if S.Tests n then
    match evkOfWord pk with
    | .key ek =>
      match translate C.2 with
      | .inl b => pure (constantBundle S n (ek.boundary.getLastD 0) b)
      | .inr D => clocks.evaluate n (.key ek) ⟨C.1, D⟩ (cs.map (List.take (freshWidth S n)))
    | .empty | .zero => pure (List.replicate (ciphertextWidth S n) false)
  else pure [C.2.eval Boolean.interpretation (fun i => (cs.getD i []).headD false) 0]

/-- The D6 scheme using the chosen raw clocked algorithms. -/
noncomputable def wrappedScheme (S : LevelledSetup) (clocks : RawClocks) : LevelledScheme where
  keyGen n L := keyWords S n <$> (S.keyGen n (2 * L)).run
  encrypt n pk b := padWord (ciphertextWidth S n) <$> clocks.encrypt n (pkOfWord pk) b
  evaluate n pk C cs := normalizeWord (ciphertextWidth S n) <$> evalBeforeNormalize S clocks n pk C cs
  decrypt n sk c := clocks.decrypt n (secretOfWord S n sk) c

@[simp] theorem evkOfWord_encode (pk : PublicKey) (evk : EvaluationKey) :
    evkOfWord (encPublicPart (pk, evk)) = evk := by
  classical
  unfold evkOfWord
  rw [dite_eq_left (show ∃ x, encPublicPart x = encPublicPart (pk, evk) from ⟨_, rfl⟩)]
  exact congrArg Prod.snd (encPublicPart.injective (Classical.choose_spec
    (show ∃ x, encPublicPart x = encPublicPart (pk, evk) from ⟨_, rfl⟩)))

/-- Every Eval result has the required width, even when its key, inputs, or circuit are malformed. -/
theorem wrapped_evaluate_length (S : LevelledSetup) (clocks : RawClocks) (n : ℕ)
    (pk : List Bool) (C : Σ m, Circuit Boolean.signature m 1) (cs : List (List Bool))
    (c : List Bool) (hc : c ∈ (ProbComp.eval ((wrappedScheme S clocks).evaluate n pk C cs)).support) :
    c.length = ciphertextWidth S n := by
  rw [wrappedScheme, ProbComp.eval_map] at hc
  obtain ⟨result, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
  exact length_normalizeWord _ _

/-- Every depth has the same secret and ciphertext widths. -/
theorem wrapped_fixedWidth (S : LevelledSetup) (clocks : RawClocks) (L : ℕ → ℕ) :
    ((wrappedScheme S clocks).atDepth L).FixedWidth (secretWidth S) (ciphertextWidth S) where
  secret_length := by
    intro n keys hk
    change keys ∈ (ProbComp.eval (keyWords S n <$> (S.keyGen n (2 * L n)).run)).support at hk
    rw [ProbComp.eval_map] at hk
    obtain ⟨k, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hk
    exact length_secretWord S n k.sk
  encrypt_length := by
    intro n keys _ b c hc
    change c ∈ (ProbComp.eval (padWord (ciphertextWidth S n) <$>
      clocks.encrypt n (pkOfWord keys.1) b)).support at hc
    rw [ProbComp.eval_map] at hc
    obtain ⟨raw, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hc
    exact length_padWord _ raw
  evaluate_length := by
    intro n keys _ C _ bits inputs _ _ c hc
    exact wrapped_evaluate_length S clocks n keys.1 C inputs c hc

/-- Doubling the advertised depth preserves a polynomial bound. -/
theorem doubled_depth_polyBounded {L : ℕ → ℕ} (hL : PolynomiallyBounded L) :
    PolynomiallyBounded (fun n => 2 * L n) := by
  obtain ⟨c, d, h⟩ := polynomiallyBounded_iff_le.mp hL
  exact polynomiallyBounded_iff_le.mpr ⟨2 * c, d, fun n => by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (h n)⟩

end LevelledHE.Lib.Main

end
