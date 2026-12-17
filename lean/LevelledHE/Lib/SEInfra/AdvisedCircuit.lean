module

public import LevelledHE.Defs.Adversary
public import LevelledHE.Defs.SE.ChainSimulator
import LevelledHE.Proofs.lem_hardwire
import CslibFrontier.Probability.PMF.Bind
public import LevelledHE.Lib.Main.Clock
public import LevelledHE.Lib.GInfraAlt.SamplerCircuit
public import CslibFrontier.Computability.Circuit.Boolean.Substitution

@[expose] public section

namespace LevelledHE.Lib.SEInfra

open Cslib Cslib.Circuits Cslib.Crypto Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- Appending a fixed coin tape as circuit constants uses only two gates. -/
def fixBooleanTape {n coins m : ℕ} (C : Circuit Boolean.signature (n + coins) m)
    (tape : BitString coins) : Circuit Boolean.signature n m :=
  C.comp (Boolean.substituteCircuit (Boolean.appendInputs tape))

@[simp] theorem size_fixBooleanTape {n coins m : ℕ}
    (C : Circuit Boolean.signature (n + coins) m) (tape : BitString coins) :
    (fixBooleanTape C tape).size = C.size + 2 := by
  simp only [fixBooleanTape, Circuit.size_comp, Boolean.size_substituteCircuit, Nat.add_comm]

@[simp] theorem eval_fixBooleanTape {n coins m : ℕ}
    (C : Circuit Boolean.signature (n + coins) m) (tape : BitString coins) (input : BitString n) :
    (fixBooleanTape C tape).eval Boolean.interpretation input =
      C.eval Boolean.interpretation (Fin.append input tape) := by
  simp only [fixBooleanTape, Circuit.eval_comp, Boolean.eval_substituteCircuit,
    Boolean.substitute_appendInputs]

/-- Keep the supported output laws of an advised test by clocking its machine in the
framed input length. A configuration fixes the unary parameter, advice and circuit input
width. As in Part I's `Main.timedOn_clock`, the clock is strict on the entire encoding.
The remaining independent fair bits are the input of the two-gate tape substitution. -/
theorem exists_advisedCircuitFamily (D : AdvisedTest)
    {ι α : Type} {enc : α ↪ List Bool} {n : α → ℕ}
    {config : α → ℕ × List Bool}
    {supported : ι → Set ((ℕ × List Bool) × List Bool)} {g : ℕ → ℕ}
    (hg : PolynomiallyBounded g)
    (hbound : ∀ i a, a ∈ supported i → D.time a ≤ g (encAdvisedInput a).length)
    (hn : ComputableInPolyTime n enc encUnary)
    (hconfig : ComputableInPolyTime config enc (encProd encUnary encBits)) :
    ∃ (coins : α → ℕ) (circuits : (a : α) → Circuit Boolean.signature (n a + coins a) 1)
      (pCoins pSize : Polynomial ℕ),
      ComputableInPolyTime (fun a => (circuits a).code) enc Boolean.encCode ∧
      (∀ a, coins a ≤ pCoins.eval (enc a).length) ∧
      (∀ a, (circuits a).size ≤ pSize.eval (enc a).length) ∧
      ∀ i a word, (config a, word) ∈ supported i → word.length = n a →
        ProbComp.eval (D.run (config a, word)) =
          (PMF.uniformOfFintype (BitString (coins a))).map
            (fun tape => (fixBooleanTape (circuits a) tape).eval Boolean.interpretation
              (BitString.ofList (n a) word) 0) := by
  let program (a : (ℕ × List Bool) × List Bool) := (fun b => [b]) <$> D.run a
  have hprogram : ComputesInTimeOn encAdvisedInput encBits D.time program := by
    obtain ⟨k, State, hfinite, machine, hmachine⟩ := D.realized
    refine ⟨k, State, hfinite, machine, fun a => ⟨?_, (hmachine a).2⟩⟩
    simp only [program, ProbComp.eval_map, PMF.map_comp]
    exact (hmachine a).1
  obtain ⟨clock, hclock, hclock_eval⟩ :=
    Main.timedOn_clock ⟨D.time, hprogram, hbound⟩ hg (fun i a ha => le_rfl)
  let configured (a : α × List Bool) := clock (config a.1, a.2)
  have hconfigured : IsPPTOn (encProd enc encBits) encBits configured :=
    hclock.preprocess ((hconfig.comp (fst enc encBits)).prod (snd enc encBits))
  obtain ⟨coins, circuits, pCoins, pSize, hgen, hcoins, hsize, hsim⟩ :=
    GInfraAlt.exists_samplerCircuitFamily hconfigured hn
      (show ComputableInPolyTime (fun _ : α => 1) enc encUnary from const 1)
  refine ⟨coins, circuits, pCoins, pSize, hgen, hcoins, hsize, ?_⟩
  intro i a word ha hw
  have heq : ProbComp.eval (configured (a, word)) = ProbComp.eval (program (config a, word)) :=
    hclock_eval i (config a, word) ha
  have houtputs : ∀ output ∈ (ProbComp.eval (configured (a, word))).support, output.length = 1 := by
    intro output hout
    rw [heq, show ProbComp.eval (program (config a, word)) =
      (ProbComp.eval (D.run (config a, word))).map (fun b => [b]) from ProbComp.eval_map _ _] at hout
    obtain ⟨b, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hout
    rfl
  have h := (heq.symm.trans (hsim a word hw houtputs))
  have hword : List.ofFn (BitString.ofList (n a) word) = word := by
    rw [BitString.ofFn_ofList_eq_take, ← hw, List.take_left' rfl]
  rw [← hword, GInfraAlt.uniformCircuitOutputs_eq_map_eval, hword] at h
  have hh := congrArg (PMF.map (fun (w : List Bool) => w.headD false)) h
  simp only [program, ProbComp.eval_map, PMF.map_comp] at hh
  have hhead : ((fun w : List Bool => w.headD false) ∘ fun b : Bool => [b]) = id := rfl
  rw [hhead, PMF.map_id] at hh
  convert hh using 2
  funext tape
  simp only [eval_fixBooleanTape, Function.comp_apply, List.ofFn_succ, List.headD_cons]

/-- Fixing a fair tape that maximizes the distinguishing gap preserves at least the
advantage of the advised test. The law identity is needed only on the two supports.
This instantiates Part I's `lem_hardwire` with a test reading the single output bit. -/
theorem exists_tapeFixedCircuit_advantage (D : AdvisedTest) {k n coins : ℕ}
    (advice : List Bool) (C : Circuit Boolean.signature (n + coins) 1)
    (P Q : PMF (List Bool))
    (hmix : ∀ word ∈ P.support ∪ Q.support,
      ProbComp.eval (D.atSize k advice word) =
        (PMF.uniformOfFintype (BitString coins)).map
          (fun tape => SE.evalBooleanWord (fixBooleanTape C tape) word 0)) :
    ∃ B : SE.BinaryBooleanCircuit n 1, B.size = C.size + 2 ∧
      (D.advantage k advice P Q : ℝ) ≤ SE.circuitAdvantage B P Q := by
  classical
  let tapeLaw := PMF.uniformOfFintype (BitString coins)
  let asWord (tape : BitString coins) (word : List Bool) :=
    [SE.evalBooleanWord (fixBooleanTape C tape) word 0]
  let test (word : List Bool) : ProbComp Bool := pure (word.headD false)
  let accept (X : PMF (List Bool)) := ((distinguishingGame X test).succProbability : ℝ)
  have hfixed (X : PMF (List Bool)) (tape : BitString coins) :
      accept (X.map (asWord tape)) =
        (X.map (fun word => SE.evalBooleanWord (fixBooleanTape C tape) word 0) true).toReal := by
    unfold accept
    rw [Game.coe_succProbability, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    rfl
  have hmean (X : PMF (List Bool)) (hX : X.support ⊆ P.support ∪ Q.support) :
      distinguishingGame X (D.atSize k advice) =
        distinguishingGame (tapeLaw.bind fun tape => X.map (asWord tape)) test := by
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
      test, ProbComp.eval_pure, asWord]
    rw [PMF.bind_comm tapeLaw X]
    apply Cslib.Probability.PMF.bind_congr_on_support
    intro word hw
    exact hmix word (hX hw)
  obtain ⟨hgap, tape, _, _, hmax⟩ :=
    lem_hardwire (BitString coins) (List Bool) (List Bool) tapeLaw P Q test asWord asWord
  refine ⟨fixBooleanTape C tape, size_fixBooleanTape C tape, ?_⟩
  rw [AdvisedTest.advantage, hmean P (fun _ hw => Or.inl hw), hmean Q (fun _ hw => Or.inr hw),
    Game.coe_advantage]
  change |accept _ - accept _| ≤ _
  rw [hgap]
  change _ ≤ |accept (P.map (asWord tape)) - accept (Q.map (asWord tape))| at hmax
  rw [hfixed, hfixed] at hmax
  exact hmax

end LevelledHE.Lib.SEInfra

end
