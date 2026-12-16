module

public import LevelledHE.Statements.thm_g_levelled
public import LevelledHE.Proofs.lem_g_correct
public import LevelledHE.Proofs.lem_g_efficiency
public import LevelledHE.Proofs.lem_g_secure
public import LevelledHE.Proofs.lem_g_params
public import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.GInfra.Precision

@[expose] public section

namespace LevelledHE

open Cslib Cslib.Crypto Cslib.Probability Filter LevelledHE.G
open LevelledHE.Lib.GSecurity
open LevelledHE.P2 (BooleanCircuit)
open scoped NNReal

private theorem levelledEval_installedError (F : ActionFamily) (p : Params)
    (hF : F.BoundsHoldAt p.b) (evk : List Bool) (C : BooleanCircuit)
    (ciphertexts : List (List Bool)) :
    (levelledEval F p evk (some C) ciphertexts).ScheduleHasError (EvalSchedule.ofCoh F) := by
  unfold levelledEval
  split
  · split
    · apply Lib.GInfra.installedPrecision_ofRaw
      intro D hD
      have hpp := F.descriptionWord _ _ _ hD
      exact hF.2.2 D (show F.description p.b D.pp = some D by rw [hpp]; exact hD)
    · exact Or.inl rfl
  · exact Or.inl rfl

private theorem levelledUniformCorrectness (F : ActionFamily) (depths arities : ℕ → ℕ)
    (hd : PolynomiallyBounded depths) (ha : PolynomiallyBounded arities) :
    ∃ error : ℕ → ℝ≥0, Negligible error ∧ ∀ᶠ lam : ℕ in Filter.atTop,
      ∀ (C : BooleanCircuit) (bits : List Bool) (schedule : EvalSchedule),
        C.depth ≤ depths lam → C.1 = arities lam → bits.length = C.1 →
        (levelledScheme F).HonestEvalImplementationsHaveError lam schedule (depths lam) C bits →
        ((levelledScheme F).correctnessGameWithSchedule lam schedule (depths lam) C bits).succProbability ≤
          error lam := by
  refine ⟨fun lam => Real.toNNReal (levelledCorrectnessError (G.params lam)
    (depths lam) (arities lam)), correctnessError_negligible lem_g_params hd ha, ?_⟩
  filter_upwards [eventualEvalParametersReady lem_g_params, lem_g_params.2.2.2.2.2.2 F] with
    lam hparams hF
  intro C bits schedule hdepth harity hlength hsched
  let messages : Fin C.1 → Bool := fun i => bits[i.val]?.getD false
  have hmessages : List.ofFn messages = bits := by
    apply List.ext_getElem
    · simpa using hlength.symm
    · intro i hi h'i
      simp [messages, List.getElem?_eq_getElem h'i]
  have hcorrect := (lem_g_correct F (G.params lam) hparams hF (depths lam) C hdepth schedule).2
    messages
  simp only [hmessages] at hcorrect
  apply NNReal.coe_le_coe.mp
  apply (hcorrect hsched).trans
  rw [harity, Real.coe_toNNReal _ (by unfold levelledCorrectnessError setupError actionError levelledLaneError; positivity)]

private theorem leaves_imp {κ p n : ℕ} {α : Type} {P Q : α → Prop}
    {program : P2.Program κ p n α} (h : program.AllLeaves P) (hPQ : ∀ x, P x → Q x) :
    program.AllLeaves Q := by
  induction program with
  | done a => exact hPQ a h
  | gate op wires tail ih => exact ih h
  | primitive op wires next ih => exact fun bits => ih bits (h bits)
  | measure wire next ih => exact fun bit => ih bit (h bit)

theorem thm_g_levelled : Statements.thm_g_levelled := by
  obtain ⟨B, hB, hwidth, hefficiency⟩ := lem_g_efficiency
  refine ⟨B, hB, ?_⟩
  intro F
  obtain ⟨⟨P, _, _, hkeys, _, _, _, hclassical, heval⟩, _, hformat⟩ := hefficiency F
  refine ⟨fun lam => levelledOutputWidth (G.params lam), fun _ _ => rfl, ?_, hwidth,
    levelledUniformCorrectness F, ?_⟩
  · intro lam depth keys hkey
    exact (hkeys lam depth keys hkey).2.2
  · intro ε hDDH
    refine ⟨?_, ?_, ?_, hclassical, heval, ?_⟩
    · intro depths circuits bits schedules hd ha hdepth hlength hsched
      obtain ⟨error, herror, hcorrect⟩ := levelledUniformCorrectness F depths
        (fun lam => (circuits lam).1) hd ha
      apply negligible_of_eventually_le herror
      filter_upwards [hcorrect] with lam h
      exact h (circuits lam) (bits lam) (schedules lam) (hdepth lam) rfl (hlength lam) (hsched lam)
    · filter_upwards [lem_g_params.2.2.2.2.2.2 F] with lam hF
      intro depth C bits _ _ keys hkeys ciphertexts hciphertexts
      exact levelledEval_installedError F (G.params lam) hF keys.evalKey C ciphertexts
    · refine ⟨⟨1, ?_⟩, ?_⟩
      · filter_upwards [hwidth.2 1 (by norm_num)] with lam h
        rw [Real.rpow_one] at h
        rw [pow_one]
        exact_mod_cast h
      · intro lam depth keys hkeys word ciphertexts
        apply leaves_imp (hformat lam keys.evalKey word ciphertexts)
        exact fun output h => h.1.le
    · intro depths hdepths
      exact (lem_g_secure F ε hDDH depths hdepths).2.1

end LevelledHE

end
