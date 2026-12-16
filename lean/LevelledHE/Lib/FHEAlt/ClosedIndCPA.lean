module

public import LevelledHE.Lib.FHEAlt.ClosedViewFormat
public import LevelledHE.Lib.FHE.CycleSecurity
public import LevelledHE.Lib.Secure.Adaptive
import LevelledHE.Lib.Efficiency.SizeBounds
import LevelledHE.Lib.Samplers.Retry
import CslibFrontier.Probability.PMF.Bind

/-! Transfer fixed-pair closed-game security to the wrapper’s chosen-pair IND-CPA game. -/

@[expose] public section

namespace LevelledHE.Lib.FHEAlt

open Cslib Cslib.Crypto Cslib.Probability Lib.Secure Turing.MultiTapeTM

private theorem closedView_eval_map (S : LevelledSetup) (n : ℕ) (b : Bool)
    (encode : ClosedView → List Bool) :
    (ProbComp.eval (S.closedView n b).run).map encode =
      (ProbComp.eval (S.closedKeyGen n).run).bind fun keys =>
        (ProbComp.eval (S.closedEnc n keys.pk b).run).map fun ct =>
          encode ⟨keys.pk, keys.evk, ct⟩ := by
  simp only [LevelledSetup.closedView, DrawComp.run, Lib.Samplers.eval_cappedRun,
    OracleComp.evalWith_bind, OracleComp.evalWith_pure, PMF.map, PMF.bind_bind,
    PMF.pure_bind, Function.comp_apply]
  rfl

/-- The fixed public word includes the evaluation key and the challenge is encrypted under the
generated public modulus. These are the wrapper agreements needed by the game transfer. -/
private theorem fixedBitView_eq_closedGameLaw_map
    (ha : Statements.lem_admissible) (S : LevelledSetup)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (keyWords : ℕ → ClosedKeys → List Bool × List Bool)
    (hGen : ∀ n, keyGen n = keyWords n <$> (S.closedKeyGen n).run)
    (hPublic : ∀ n keys, (keyWords n keys).1 = encClosedPublicPart (S.tp n) (keys.pk, keys.evk))
    (hEnc : ∀ n keys, FHE.ClosedKeyShape S n keys → ∀ b,
      encrypt n (keyWords n keys).1 b = (S.closedEnc n keys.pk b).run)
    (b : Bool) (n : ℕ) :
    fixedBitView keyGen encrypt b n =
      (FHE.closedGameLaw S n b).map (closedViewToFixedPair (Main.factorWidth S n)) := by
  rw [fixedBitView, hGen, ProbComp.eval_map, PMF.map_comp, PMF.bind_map,
    FHE.closedGameLaw, PMF.map_comp, closedView_eval_map]
  apply PMF.bind_congr_on_support
  intro keys hkeys
  have hs := FHE.closedKeyShape_of_mem ha S n hkeys
  simp only [Function.comp_apply]
  rw [hEnc n keys hs, hPublic n keys]
  apply PMF.map_congr_on_support
  intro ct hct
  exact (closedViewToFixedPair_enc S n hs ct (Main.length_raw_enc S n keys.pk b ct hct)).symm

/-- Closed fixed-pair game security implies chosen-pair IND-CPA for a wrapper with the same
public data and encryption law. The modulus width is provided in polynomially bounded advice. -/
theorem closedWrapper_indcpa
    (ha : Statements.lem_admissible) (S : LevelledSetup)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (keyWords : ℕ → ClosedKeys → List Bool × List Bool)
    (hGen : ∀ n, keyGen n = keyWords n <$> (S.closedKeyGen n).run)
    (hPublic : ∀ n keys, (keyWords n keys).1 = encClosedPublicPart (S.tp n) (keys.pk, keys.evk))
    (hEnc : ∀ n keys, FHE.ClosedKeyShape S n keys → ∀ b,
      encrypt n (keyWords n keys).1 b = (S.closedEnc n keys.pk b).run)
    (hClosed : NonuniformlyIndistinguishable (fun n => FHE.closedGameLaw S n false)
      (fun n => FHE.closedGameLaw S n true)) :
    Encryption.NonuniformINDCPAOn (fun _ _ _ _ => true) encBool keyGen encrypt := by
  have hWidth : PolynomiallyBounded (Main.factorWidth S) := by
    apply (Lib.Efficiency.polynomiallyBounded_t S).mono_of_le
    intro n
    unfold Main.factorWidth
    split
    · exact le_rfl
    · exact Nat.zero_le _
  apply nonuniform_indcpa_of_fixed_bits
  have hLaw (b : Bool) : fixedBitView keyGen encrypt b =
      fun n => (FHE.closedGameLaw S n b).map (closedViewToFixedPair (Main.factorWidth S n)) :=
    funext (fixedBitView_eq_closedGameLaw_map ha S keyGen encrypt keyWords hGen hPublic hEnc b)
  rw [hLaw false, hLaw true]
  exact FHE.nonuniformlyIndistinguishable_map_with_parameter hClosed hWidth
    closedViewToFixedPair_polyTime

end LevelledHE.Lib.FHEAlt

end
