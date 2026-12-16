module

public import LevelledHE.Defs.Amend.Acyclic
public import LevelledHE.Sanity.Cycle

/-! Checks of the acyclic projection, the exact hybrids, and the capped PKE draw program. -/

@[expose] public section

namespace LevelledHE.Sanity.Amend.Acyclic

open Cslib Cslib.Probability

private theorem fixture_fields : rList Sanity.Cycle.encodingParams = [3, 5] := by
  simp only [rList, Sanity.Cycle.encodingParams]
  rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]

/-- The fixture retains the matrix and exponent in each field's fixed-width encoding. -/
theorem public_key_fields :
    let v := Sanity.Cycle.testView
    encAcyclicPublicKey Sanity.Cycle.encodingParams
      ⟨v.modulus, v.modulus, v.matrices, v.maskedExponents, v.monomials⟩ =
        writeBits 4 3 ++ ([0, 1, 2, 0, 2, 0, 1, 2] : List ℕ).flatMap (writeBits 2) ++
          ([4, 3, 2, 1, 0, 4, 3, 2, 4, 3, 2, 1] : List ℕ).flatMap (writeBits 3) := by
  simp only [encAcyclicPublicKey, encClosedTransitionData, fixture_fields]
  rfl

/-- Appending the one monomial block gives a different word in the same fixture. -/
theorem public_key_rejects_monomials :
    let v := Sanity.Cycle.testView
    let data : TransitionData := ⟨v.modulus, v.modulus, v.matrices, v.maskedExponents, v.monomials⟩
    encAcyclicPublicKey Sanity.Cycle.encodingParams data ≠
      encClosedTransitionData Sanity.Cycle.encodingParams data := by
  simp only [encAcyclicPublicKey, encClosedTransitionData, fixture_fields]
  decide

theorem initial_hybrid (P : SchemeParams) (N : ℕ) (b : Bool) :
    drawAcyclicHybrid P N b 0 = (do
      let π := P.toTransitionParams
      let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
      let c ← drawCleanBit P.t N b
      pure (encAcyclicPublicKey π ⟨N, N, A, y, []⟩ ++ writeBits (4 * P.t) c)) := by
  simp [drawAcyclicHybrid]

/-- Keep weight-one masks so the two fields can give distinct masked exponents. -/
private noncomputable def hybridParams : SchemeParams :=
  { Sanity.Cycle.testParams with tau := fun _ => 1, w := fun _ => 1 }

/-- At cut one the fixture redraws the field-3 vector and keeps the field-5 masked exponent. -/
private theorem intermediate_hybrid (N : ℕ) (b : Bool) :
    let P := hybridParams
    let π := P.toTransitionParams
    drawAcyclicHybrid P N b 1 = (do
      let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
      let uniform₃ ← (List.range (4 * P.t)).mapM fun _ => drawField P.t 3
      let c ← drawCleanBit P.t N b
      pure (encAcyclicPublicKey π ⟨N, N, A, uniform₃ :: y.tail, []⟩ ++ writeBits (4 * P.t) c)) := by
  have hFields : rList hybridParams.toTransitionParams = [3, 5] := fixture_fields
  simp [drawAcyclicHybrid, hFields]

/-- After all field vectors have been redrawn, the challenge is still a clean-bit draw. -/
theorem last_field_hybrid_draws_clean_bit (P : SchemeParams) (N : ℕ) (b : Bool) :
    let π := P.toTransitionParams
    let fields := rList π
    drawAcyclicHybrid P N b fields.length = (do
      let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
      let uniform ← fields.mapM fun r => (List.range (4 * P.t)).mapM fun _ => drawField P.t r
      let c ← drawCleanBit P.t N b
      pure (encAcyclicPublicKey π ⟨N, N, A, uniform ++ y.drop fields.length, []⟩ ++
        writeBits (4 * P.t) c)) := by
  simp only [drawAcyclicHybrid, Nat.lt_irrefl, ite_false, List.take_length]

/-- Delaying the switch to a uniform challenge would retain `b` in the terminal hybrid. -/
theorem terminal_hybrid_forgets_bit (P : SchemeParams) (N : ℕ) :
    let h := (rList P.toTransitionParams).length + 1
    drawAcyclicHybrid P N false h = drawAcyclicHybrid P N true h := by
  simp only [drawAcyclicHybrid, Nat.lt_succ_self, ite_true]

theorem passing_exact_game (S : LevelledSetup) (lam h : ℕ) (b : Bool) (ht : S.Tests lam) :
    S.acyclicGame lam h b = (do
      let m ← dcrModulusLaw (S.prm lam).t
      (drawAcyclicHybrid (S.prm lam) m.modulus b h).exactEval) := by
  simp only [LevelledSetup.acyclicGame, ht, ite_true]

/-- The guarded exact game gives an empty view even for bit one at a failed parameter. -/
theorem failed_exact_game (S : LevelledSetup) (lam h : ℕ) (ht : ¬ S.Tests lam) :
    S.acyclicGame lam h true = PMF.pure [] := by
  simp only [LevelledSetup.acyclicGame, ht, ite_false]

theorem failed_keygen (S : LevelledSetup) (lam : ℕ) (ht : ¬ S.Tests lam) :
    S.acyclicKeyGen lam = pure ((.empty, []), .empty) := by
  simp only [LevelledSetup.acyclicKeyGen, ht, ite_false]

/-- Pin the ordinary sampler program. A call to `drawTransition` would also spend randomness
on monomial units, even if the program later dropped those units from the public word. -/
theorem keygen_draws_no_monomials (S : LevelledSetup) (lam : ℕ) (ht : S.Tests lam) :
    S.acyclicKeyGen lam = (do
      let P := S.prm lam
      let π := S.tp lam
      match ← drawModulus P.t (logLam lam) with
      | none => pure ((.modulus 0, writeBits (4 * P.t) 0), .factors 0 0)
      | some (p, q) =>
        let N := p * q
        let (A, _, y) ← drawMasked P (fun i => (decExp N π.Q).testBit i)
        pure ((.modulus N, encAcyclicPublicKey π ⟨N, N, A, y, []⟩), .factors p q)) := by
  simp only [LevelledSetup.acyclicKeyGen, LevelledSetup.tp, ht, ite_true]
  rfl

/-- On the clear branch the capped experiment appends the fresh ciphertext, which is `b`. -/
theorem capped_game_clear (S : LevelledSetup) (lam : ℕ) (b : Bool) (ht : ¬ S.Tests lam) :
    S.acyclicCappedGame lam b = PMF.pure [b] := by
  simp [LevelledSetup.acyclicCappedGame, failed_keygen S lam ht,
    LevelledSetup.closedEnc, LevelledSetup.enc, ht, DrawComp.run, cappedRun]

end LevelledHE.Sanity.Amend.Acyclic

end
