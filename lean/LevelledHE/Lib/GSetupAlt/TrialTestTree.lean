module

public import LevelledHE.Lib.GSetupAlt.TrialFourierRegister
public import LevelledHE.Lib.GTransition.Mixture
public import LevelledHE.Lib.GSetup.Recorded
import LevelledHE.Lib.GLevelled.ProgramFacts

@[expose] public section

namespace LevelledHE.Lib.GSetupAlt

open G P2 Cslib.Quantum Cslib.Probability Matrix
open Lib.GSetup (recordedBlock)
open Lib.GRead (runResult runResult_bind program_rewire_bind)
open Lib.GTransition (labelTestAmplitude labelTestAmplitude_probability density_entry_norm_le_one)

open scoped ENNReal

/-- A decision tree whose only quantum instructions are Hadamard tests. -/
inductive TrialTestTree (A : Type) where
  | done (a : A)
  | test (constant : ℕ) (sine : Bool) (next : Bool → TrialTestTree A)

namespace TrialTestTree

variable {A B : Type}

def bind (p : TrialTestTree A) (next : A → TrialTestTree B) : TrialTestTree B :=
  match p with
  | .done a => next a
  | .test constant sine more => .test constant sine (fun bit => (more bit).bind next)

instance : Monad TrialTestTree where
  pure := .done
  bind := bind

instance : LawfulMonad TrialTestTree := by
  refine LawfulMonad.mk' _ ?_ (fun _ _ => rfl) ?_
  · intro A p
    change p.bind done = p
    induction p with
    | done => rfl
    | test constant sine next ih => simp only [bind, ih]
  · intro A B C p f g
    change (p.bind f).bind g = p.bind (fun a => (f a).bind g)
    induction p with
    | done => rfl
    | test constant sine next ih => simp only [bind, ih]

def sample (constant : ℕ) (sine : Bool) : TrialTestTree Bool :=
  .test constant sine .done

/-- Expand the tests into the frozen quantum program. -/
def toProgram (b order width : ℕ) : TrialTestTree A → P2.Program b width (trialTestQubits b) A
  | .done a => .done a
  | .test constant sine next =>
    (G.hadamardTest b order width constant sine).bind (fun bit => toProgram b order width (next bit))

theorem toProgram_bind (b order width : ℕ) (p : TrialTestTree A) (next : A → TrialTestTree B) :
    (p.bind next).toProgram b order width =
      (p.toProgram b order width).bind (fun a => (next a).toProgram b order width) := by
  induction p with
  | done a => rfl
  | test constant sine nextTest ih =>
    simp only [bind, toProgram, ih]
    exact (bind_assoc (m := P2.Program b width (trialTestQubits b)) _ _ _).symm

theorem toProgram_sample (b order width constant : ℕ) (sine : Bool) :
    (sample constant sine).toProgram b order width = G.hadamardTest b order width constant sine := by
  change (G.hadamardTest b order width constant sine >>= pure) = _
  exact bind_pure _

/-- At a fixed Fourier label each test is a Bernoulli draw with its Hadamard-test law. -/
noncomputable def classicalLaw {order : ℕ} (label : ZMod order) : TrialTestTree A → PMF A
  | .done a => PMF.pure a
  | .test constant sine next =>
    (labelTestLaw (groupTurns (label * (constant : ZMod order))) sine).bind
      (fun bit => classicalLaw label (next bit))

theorem classicalLaw_bind {order : ℕ} (label : ZMod order)
    (p : TrialTestTree A) (next : A → TrialTestTree B) :
    (p.bind next).classicalLaw label =
      (p.classicalLaw label).bind (fun a => (next a).classicalLaw label) := by
  induction p with
  | done a => simp only [bind, classicalLaw, PMF.pure_bind]
  | test constant sine nextTest ih =>
    simp only [bind, classicalLaw, ih, PMF.bind_bind]

theorem classicalLaw_sample {order : ℕ} (label : ZMod order) (constant : ℕ) (sine : Bool) :
    (sample constant sine).classicalLaw label =
      labelTestLaw (groupTurns (label * (constant : ZMod order))) sine := by
  change (labelTestLaw (groupTurns (label * (constant : ZMod order))) sine).bind PMF.pure = _
  exact PMF.bind_pure _

/-- Run the physical tests on the encoded actor register and retain the trial qubit. -/
noncomputable def runReadout {b : ℕ} (D : G.GroupAction b) (p : TrialTestTree A)
    (ρ : Density (QWord (1 + trialTestQubits b))) : PMF (A × Density (QWord 1)) :=
  (runResult D.coherentGate .exact ((p.toProgram b D.order D.pointBits).rewire (trialTestWires b)) ρ).map
    (fun (a, post) => (a, retainQubit (trialRetainedWire b) post))

private theorem runReadout_done {b : ℕ} (D : G.GroupAction b) (a : A)
    (ρ : Density (QWord (1 + trialTestQubits b))) :
    (done a).runReadout D ρ = PMF.pure (a, retainQubit (trialRetainedWire b) ρ) := by
  simp only [runReadout, runResult, toProgram, P2.Program.rewire, G.Program.runJointFrom, PMF.pure_map]

private theorem runReadout_test {b : ℕ} (D : G.GroupAction b) (constant : ℕ) (sine : Bool)
    (next : Bool → TrialTestTree A) (ρ : Density (QWord (1 + trialTestQubits b)))
    (law : PMF Bool) (post : Bool → Density (QWord (1 + trialTestQubits b)))
    (h : G.Program.runJointFrom D.coherentGate .exact
      ((G.hadamardTest b D.order D.pointBits constant sine).rewire (trialTestWires b)) ρ [] [] =
      law.map (fun bit => ([bit], [bit], bit, post bit))) :
    (test constant sine next).runReadout D ρ =
      law.bind (fun bit => (next bit).runReadout D (post bit)) := by
  rw [runReadout, toProgram, program_rewire_bind, runResult_bind, PMF.map_bind]
  have hlaw :
      runResult D.coherentGate .exact
          ((G.hadamardTest b D.order D.pointBits constant sine).rewire (trialTestWires b)) ρ =
        law.map fun bit => (bit, post bit) := by
    rw [runResult, h, PMF.map_comp]
    rfl
  rw [hlaw, PMF.bind_map]
  rfl

end TrialTestTree

/-- Recording the classical result commutes with a finite mixture of density ensembles. -/
theorem recordedBlock_bind_finite {A B X : Type*} [DecidableEq A] [Fintype B]
    [Fintype X] [DecidableEq X] (law : PMF B) (post : B → PMF (A × Density X)) (a : A) :
    recordedBlock (law.bind post) a =
      ∑ b, ((law b).toReal : ℂ) • recordedBlock (post b) a := by
  classical
  ext x y
  simp only [recordedBlock, Matrix.submatrix_apply, PrimitiveCode.recordedState, Matrix.of_apply,
    ite_true, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hs (b : B) :
      Summable (fun state : Density X =>
        ((law b).toReal : ℂ) * ((((post b) (a, state)).toReal : ℂ) * state.val x y)) := by
    apply Summable.mul_left
    have hi : Function.Injective (Prod.mk a : Density X → A × Density X) :=
      fun _ _ h => congrArg Prod.snd h
    refine Summable.of_norm_bounded ((PMF.summable_toReal (post b)).comp_injective hi)
      (fun state => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (density_entry_norm_le_one state x y)
  calc
    _ = ∑' state : Density X, ∑ b,
        ((law b).toReal : ℂ) * ((((post b) (a, state)).toReal : ℂ) * state.val x y) := by
      apply tsum_congr
      intro state
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum (fun b _ =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)), Complex.ofReal_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun b _ => hs b)]
      simp only [tsum_mul_left]

/-- The density block of a sample drawn from a classical law with one fixed quantum state. -/
theorem recordedBlock_map_const {A X : Type*} [DecidableEq A] [Fintype X]
    (law : PMF A) (ρ : Density X) (a : A) :
    recordedBlock (law.map (fun k => (k, ρ))) a = ((law a).toReal : ℂ) • ρ.val := by
  classical
  have hsupport (state : Density X) (hs : (a, state) ∈ (law.map (fun k => (k, ρ))).support) :
      state ∈ ({ρ} : Finset (Density X)) := by
    obtain ⟨k, _, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact Finset.mem_singleton.mpr (congrArg Prod.snd he).symm
  rw [Lib.GSetup.recordedBlock_eq_sum _ _ _ hsupport, Finset.sum_singleton]
  have hvalue : (law.map (fun k => (k, ρ))) (a, ρ) = law a := by
    rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' hne
      simp [Ne.symm hne]
  rw [hvalue]
  ext x y
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem recordedBlock_pure {A X : Type*} [DecidableEq A] [Fintype X]
    (a result : A) (ρ : Density X) :
    recordedBlock (PMF.pure (a, ρ)) result =
      (((PMF.pure a) result).toReal : ℂ) • ρ.val := by
  simpa only [PMF.pure_map] using recordedBlock_map_const (PMF.pure a) ρ result

/-- The complete tree is a classical mixture over the Fourier diagonal blocks for the retained
qubit. A scalar multiple of the input density permits this rule to compose through
subnormalized outcome branches, including branches of weight zero. -/
theorem TrialTestTree.runReadout_recordedBlock {b : ℕ} {A : Type} (D : G.GroupAction b) [DecidableEq A]
    (p : TrialTestTree A) (ρ : Density (QWord (1 + trialTestQubits b)))
    (weight : ℂ) (ψ : D.Group × QWord 1 → ℂ)
    (hρ : weight • ρ.val = pureState (WithLp.toLp 2 (trialDecode D.orderUpper.le ψ)))
    (result : A) :
    weight • recordedBlock (p.runReadout D ρ) result =
      ∑ label : D.Group, (((p.classicalLaw label) result).toReal : ℂ) •
        pureState (WithLp.toLp 2 (fun x => ψ (label, x))) := by
  classical
  induction p generalizing ρ weight ψ with
  | done a =>
    rw [TrialTestTree.runReadout_done, recordedBlock_pure]
    simp only [TrialTestTree.classicalLaw, ← Finset.smul_sum, smul_comm weight]
    rw [← trialRetainedMatrix_density, ← trialRetainedMatrix_smul, hρ, trialRetainedMatrix_trialDecode]
  | test constant sine next ih =>
    obtain ⟨law, post, hrun, hK⟩ :=
      runJointFrom_hadamardTest_rewire_branches D.coherentGate .exact (trialTestWires b)
        D.order constant sine ρ [] []
    let amp (bit : Bool) (label : D.Group) :=
      labelTestAmplitude (groupTurns (label * (constant : D.Group))) sine bit
    let ψ' (bit : Bool) (p : D.Group × QWord 1) := amp bit p.1 * ψ p
    have hpost (bit : Bool) :
        (weight * (law bit).toReal) • (post bit).val =
          pureState (WithLp.toLp 2 (trialDecode D.orderUpper.le (ψ' bit))) := by
      let K := placedHadamardTestKraus (trialTestWires b) D.order constant sine bit
      have hk : K * ρ.val * star K = (law bit).toReal • (post bit).val := hK bit
      have hc : ((law bit).toReal : ℂ) • (post bit).val = K * ρ.val * star K := by
        rw [hk]
        ext x y
        simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [← smul_smul, hc, ← Matrix.smul_mul, ← Matrix.mul_smul, hρ,
        star_eq_conjTranspose, mul_pureState_mul_conjTranspose, WithLp.ofLp_toLp]
      rw [placedHadamardTestKraus_trialDecode]
    have hr := TrialTestTree.runReadout_test D constant sine next ρ law post hrun
    rw [hr, recordedBlock_bind_finite, Finset.smul_sum]
    simp_rw [smul_smul, ih _ _ _ _ (hpost _)]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro label _
    have hscalar (bit : Bool) :
        pureState (WithLp.toLp 2 (fun x => ψ' bit (label, x))) =
          (((labelTestLaw (groupTurns (label * (constant : D.Group))) sine) bit).toReal : ℂ) •
            pureState (WithLp.toLp 2 (fun x => ψ (label, x))) := by
      change pureState (amp bit label • WithLp.toLp 2 (fun x => ψ (label, x))) = _
      rw [pureState_smul, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm,
        labelTestAmplitude_probability]
    simp_rw [hscalar, smul_smul]
    rw [TrialTestTree.classicalLaw, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun bit _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun bit _ => ?_
    rw [ENNReal.toReal_mul, Complex.ofReal_mul, mul_comm]

end LevelledHE.Lib.GSetupAlt

end
