module

public import LevelledHE.Lib.SEClosed.Keys
import LevelledHE.Proofs.lem_se_closed_correct
import CslibFrontier.Languages.Probabilistic.Notation

@[expose] public section

namespace LevelledHE.Lib.SEClosed

open Cslib Cslib.Probability

/-- One evaluation on accepted good words obeys the encoded-bundle correctness bound. -/
theorem closedEval_bad_of_good_words {lam : ℕ} (ht : SE.SetupTests lam)
    {key : SE.ClosedKey (SE.params lam).toTransitionParams} (hk : key.Valid)
    {m : ℕ} (C : SE.SchemeCircuit m) (inputs : Fin m → List Bool) (bits : Fin m → Bool)
    (hgood : ∀ i, SE.closedGood lam key.words.sk (inputs i) (bits i)) :
    Pr[(SE.closedEval lam key.words.evk ⟨m, C⟩ (List.ofFn inputs)).run.eval,
      {c | ¬ SE.closedGood lam key.words.sk c (C.eval SE.schemeInterpretation bits 0)}] ≤
      SE.closedError lam := by
  let p := SE.params lam
  have hparse (i : Fin m) : ∃ B, SE.readClosedLanes p.t p.nu (inputs i) = some B ∧
      SE.GoodBundle key.publicData.N key.x B (bits i) := by
    have hi := hgood i
    simp only [SE.closedGood, testsPass_of_tests ht, ite_true] at hi
    obtain ⟨N, x, B, hsk, hB, hb⟩ := hi
    rw [readClosedKey_secret hk] at hsk
    obtain ⟨rfl, rfl⟩ := (Prod.mk.injEq ..).mp (Option.some.inj hsk)
    exact ⟨B, hB, hb⟩
  choose B hB hgoodB using hparse
  have hwords : (List.ofFn fun i => (B i).flatMap (SE.pairWord p.t)) = List.ofFn inputs :=
    congrArg List.ofFn (funext fun i => readClosedLanes_reencode (hB i))
  have hcorrect := lem_se_closed_correct lam ht key hk m C bits B
    (fun i => readClosedLanes_length (hB i)) (fun i => readClosedLanes_encodable (hB i)) hgoodB
  have hb := hcorrect.1.trans hcorrect.2
  rw [← hwords]
  exact hb

end LevelledHE.Lib.SEClosed

end
