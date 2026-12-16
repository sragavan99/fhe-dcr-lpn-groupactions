module

public import LevelledHE.Lib.EfficiencyAlt.KeyGenMachineFactors
public import LevelledHE.Lib.Efficiency.EncryptionMachine
import LevelledHE.Lib.EfficiencyAlt.DecMachineLanes
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryTestBit
import CslibFrontier.Tactic.PolyTime

/-! Key-bit and transition draws after both factor tables have succeeded.
Ported from the first version's `KeyGenMachineLayers` module. -/

@[expose] public section

namespace LevelledHE.Lib.EfficiencyAlt

open Cslib Cslib.Probability Turing.MultiTapeTM
open Efficiency (drawRun_mapM isPPTOn_drawCleanBit)
open ComputableInPolyTime

/-- Security parameter, layer count, prime length, transitions per layer and prime sampling budget
parameter, all in unary. -/
abbrev KeyGenDrawInput := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev encKeyGenDrawInput : KeyGenDrawInput ↪ List Bool :=
  encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

abbrev KeyGenDrawInput.lam (a : KeyGenDrawInput) : ℕ := a.1
abbrev KeyGenDrawInput.layers (a : KeyGenDrawInput) : ℕ := a.2.1
abbrev KeyGenDrawInput.t (a : KeyGenDrawInput) : ℕ := a.2.2.1
abbrev KeyGenDrawInput.gamma (a : KeyGenDrawInput) : ℕ := a.2.2.2.1
abbrev KeyGenDrawInput.v (a : KeyGenDrawInput) : ℕ := a.2.2.2.2

abbrev KeyGenState := KeyGenDrawInput × KeyGenFactorTables
abbrev encKeyGenState : KeyGenState ↪ List Bool :=
  encProd encKeyGenDrawInput encKeyGenFactorTables

abbrev KeyGenTransitionInput := ℕ × ℕ × ℕ × ℕ
abbrev encKeyGenTransitionInput : KeyGenTransitionInput ↪ List Bool :=
  encProd encUnary (encProd encNat (encProd encNat encNat))

abbrev KeyGenTransition := TransitionData × List (List ℕ)
abbrev encKeyGenTransition : KeyGenTransition ↪ List Bool :=
  encProd encTransitionData (encList (encList encNat))

def keyGenBoundary (factors : KeyGenFactorTables) (i : ℕ) : KeyGenFactors :=
  factors.1.getD i (0, 0)

def keyGenInner (s : KeyGenState) (i h : ℕ) : KeyGenFactors :=
  if h < s.1.gamma then (s.2.2.getD i []).getD h (0, 0)
  else keyGenBoundary s.2 (i + 1)

private theorem polyTime_modOf : ComputableInPolyTime modOf encKeyGenFactors encNat := by
  unfold modOf
  polytime [encKeyGenFactors]

private theorem polyTime_keyGenBoundary :
    ComputableInPolyTime (fun p : KeyGenFactorTables × ℕ => keyGenBoundary p.1 p.2)
      (encProd encKeyGenFactorTables encNat) encKeyGenFactors := by
  unfold keyGenBoundary
  exact listGetD_binary (0, 0) ((fst encKeyGenFactorTables encNat).fst'.comp
    (id' : ComputableInPolyTime _ (encProd encKeyGenFactorTables encNat) _)) (snd _ _)

private abbrev StateLayer := KeyGenState × ℕ
private abbrev encStateLayer : StateLayer ↪ List Bool := encProd encKeyGenState encNat
private abbrev StateSlot := StateLayer × ℕ
private abbrev encStateSlot : StateSlot ↪ List Bool := encProd encStateLayer encNat

set_option maxHeartbeats 400000 in
private theorem polyTime_keyGenInner :
    ComputableInPolyTime (fun p : StateSlot => keyGenInner p.1.1 p.1.2 p.2)
      encStateSlot encKeyGenFactors := by
  have hp : ComputableInPolyTime (fun p : StateSlot => p.1) encStateSlot encStateLayer := fst _ _
  have hf := hp.fst'.snd'
  have hi := hp.snd'
  have hh := snd encStateLayer encNat
  have hrow := listGetD_binary (encA := encList encKeyGenFactors) ([] : List KeyGenFactors) hf.snd' hi
  have hinner := listGetD_binary (encA := encKeyGenFactors) ((0, 0) : KeyGenFactors) hrow hh
  have hb := polyTime_keyGenBoundary.comp (hf.prod (binary_add' hi (.const 1)))
  have hg : ComputableInPolyTime (fun p : StateSlot => p.1.1.1.gamma) encStateSlot encNat :=
    by polytime [encStateSlot, encStateLayer, encKeyGenState, encKeyGenDrawInput,
      KeyGenDrawInput.gamma]
  simpa only [keyGenInner, decide_eq_true_eq, Function.comp_def] using
    (binary_lt' hh hg).ite hinner hb

private theorem polyTime_boundaryModulus :
    ComputableInPolyTime (fun p : StateLayer => modOf (keyGenBoundary p.1.2 p.2))
      encStateLayer encNat :=
  polyTime_modOf.comp (polyTime_keyGenBoundary.comp ((fst encKeyGenState encNat).snd'.prod
    (snd encKeyGenState encNat)))

private theorem polyTime_innerModulus :
    ComputableInPolyTime (fun p : StateSlot => modOf (keyGenInner p.1.1 p.1.2 p.2))
      encStateSlot encNat :=
  polyTime_modOf.comp polyTime_keyGenInner

noncomputable def keyGenBits (s : KeyGenState) : ProbComp (List (List ℕ)) :=
  (List.range s.1.layers).mapM fun i =>
    let boundary := keyGenBoundary s.2 i
    (drawKeyBits s.1.t (modOf (keyGenInner s i 0))
      (decExpOfFactors boundary.1 boundary.2).testBit).run

set_option maxHeartbeats 500000 in
private theorem isPPTOn_keyGenBits :
    IsPPTOn encKeyGenState (encList (encList encNat)) keyGenBits := by
  have hbase := fst encKeyGenState encNat
  have hidx := snd encKeyGenState encNat
  have hf := polyTime_keyGenBoundary.comp (hbase.snd'.prod hidx)
  have hD := decExpOfFactors_polyTime.comp hf
  have hN := polyTime_innerModulus.comp ((id' (encIn := encStateLayer)).prod (.const 0))
  have ht : ComputableInPolyTime (fun p : StateLayer => p.1.1.t) encStateLayer encUnary :=
    by polytime [encStateLayer, encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.t]
  have hp := fst encStateLayer encNat
  have hb := binary_testBit_binary (hD.comp hp) (snd encStateLayer encNat)
  have hdraw := isPPTOn_drawCleanBit.preprocess ((ht.comp hp).prod ((hN.comp hp).prod hb))
  have hrange := range_binary.comp (unary_mul' (.const 4) ht)
  have hrow := IsPPTOn.mapMWith
    (program := fun (p : StateLayer) i =>
      let b := keyGenBoundary p.1.2 p.2
      (drawCleanBit p.1.1.t (modOf (keyGenInner p.1 p.2 0))
        ((decExpOfFactors b.1 b.2).testBit i)).run) hdraw hrange
  have hrow' : IsPPTOn encStateLayer (encList encNat) (fun p : StateLayer =>
      let boundary := keyGenBoundary p.1.2 p.2
      (drawKeyBits p.1.1.t (modOf (keyGenInner p.1 p.2 0))
        (decExpOfFactors boundary.1 boundary.2).testBit).run) :=
    hrow.congr fun p => by simp only [drawKeyBits, drawRun_mapM, Function.comp_apply]
  exact IsPPTOn.mapMWith
    (program := fun (s : KeyGenState) i =>
      let b := keyGenBoundary s.2 i
      (drawKeyBits s.1.t (modOf (keyGenInner s i 0)) (decExpOfFactors b.1 b.2).testBit).run)
    hrow' (range_binary.comp (by
    polytime [encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.layers]))

def keyGenTransitionInput (s : KeyGenState) (i h : ℕ) : KeyGenTransitionInput :=
  let source := keyGenInner s i h
  (s.1.lam, modOf source, modOf (keyGenInner s i (h + 1)), (source.1 - 1) * (source.2 - 1))

set_option maxHeartbeats 400000 in
private theorem polyTime_keyGenTransitionInput :
    ComputableInPolyTime (fun p : StateSlot => keyGenTransitionInput p.1.1 p.1.2 p.2)
      encStateSlot encKeyGenTransitionInput := by
  have hl : ComputableInPolyTime (fun p : StateSlot => p.1.1.1.lam) encStateSlot encUnary :=
    by polytime [encStateSlot, encStateLayer, encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.lam]
  have hn := polyTime_innerModulus.comp ((fst encStateLayer encNat).prod
    (binary_add' (snd encStateLayer encNat) (.const 1)))
  have hp := binary_sub' polyTime_keyGenInner.fst' (.const 1)
  have hq := binary_sub' polyTime_keyGenInner.snd' (.const 1)
  exact hl.prod (polyTime_innerModulus.prod (hn.prod (binary_mul' hp hq)))

noncomputable def keyGenTransitions (transition : KeyGenTransitionInput → ProbComp KeyGenTransition)
    (s : KeyGenState) : ProbComp (List (List KeyGenTransition)) :=
  (List.range s.1.layers).mapM fun i => (List.range s.1.gamma).mapM fun h =>
    transition (keyGenTransitionInput s i h)

set_option maxHeartbeats 400000 in
private theorem isPPTOn_keyGenTransitions
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition) :
    IsPPTOn encKeyGenState (encList (encList encKeyGenTransition)) (keyGenTransitions transition) := by
  have h := htransition.preprocess polyTime_keyGenTransitionInput
  have hrow := IsPPTOn.mapMWith
    (program := fun (p : StateLayer) j => transition (keyGenTransitionInput p.1 p.2 j))
    h (range_binary.comp (by
    polytime [encStateLayer, encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.gamma] :
      ComputableInPolyTime (fun p : StateLayer => p.1.1.gamma) encStateLayer encUnary))
  exact IsPPTOn.mapMWith
    (program := fun (s : KeyGenState) i => (List.range s.1.gamma).mapM fun h =>
      transition (keyGenTransitionInput s i h)) hrow (range_binary.comp (by
    polytime [encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.layers]))

def keyGenFinish (s : KeyGenState) (bits : List (List ℕ)) (trans : List (List KeyGenTransition)) :
    Keys :=
  { pk := .modulus (modOf (keyGenBoundary s.2 0))
    evk := .key
      { boundary := (List.range (s.1.layers + 1)).map fun i => modOf (keyGenBoundary s.2 i)
        inner := (List.range s.1.layers).map fun i =>
          (List.range s.1.gamma).map fun h => modOf (keyGenInner s i h)
        keyBits := bits
        transitions := trans.map fun row => row.map Prod.fst }
    sk := .factors (keyGenBoundary s.2 s.1.layers).1 (keyGenBoundary s.2 s.1.layers).2 }

private abbrev StateBits := KeyGenState × List (List ℕ)
private abbrev encStateBits : StateBits ↪ List Bool :=
  encProd encKeyGenState (encList (encList encNat))
private abbrev FinishInput := StateBits × List (List KeyGenTransition)
private abbrev encFinishInput : FinishInput ↪ List Bool :=
  encProd encStateBits (encList (encList encKeyGenTransition))

set_option maxHeartbeats 600000 in
private theorem polyTime_keyGenFinish :
    ComputableInPolyTime (fun p : FinishInput => keyGenFinish p.1.1 p.1.2 p.2)
      encFinishInput encKeys := by
  have hstate := (fst encStateBits (encList (encList encKeyGenTransition))).fst'
  have hlayers : ComputableInPolyTime (fun s : KeyGenState => s.1.layers)
      encKeyGenState encUnary :=
    by polytime [encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.layers]
  have hboundary :=
    mapWithInput (f := fun s i => modOf (keyGenBoundary s.2 i))
      (range_binary.comp (unary_add' hlayers (.const 1))) polyTime_boundaryModulus
  have hgamma : ComputableInPolyTime (fun p : StateLayer => p.1.1.gamma) encStateLayer encUnary :=
    by polytime [encStateLayer, encKeyGenState, encKeyGenDrawInput, KeyGenDrawInput.gamma]
  have hinner := mapWithInput
    (f := fun s i => (List.range s.1.gamma).map fun h => modOf (keyGenInner s i h))
    (range_binary.comp hlayers)
    (mapWithInput (f := fun p h => modOf (keyGenInner p.1 p.2 h))
      (range_binary.comp hgamma) polyTime_innerModulus)
  have hbits := (fst encStateBits (encList (encList encKeyGenTransition))).snd'
  have htrans := (map (map (fst encTransitionData (encList (encList encNat))))).comp
    (snd encStateBits (encList (encList encKeyGenTransition)))
  have he := encEvalKey_mk_polyTime (hboundary.comp hstate) (hinner.comp hstate) hbits htrans
  have hp := polyTime_boundaryModulus.comp (hstate.prod (.const 0))
  have hfinal := polyTime_keyGenBoundary.comp (hstate.snd'.prod
    ((by polytime : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat).comp (hlayers.comp hstate)))
  exact encKeys_mk_polyTime (encPublicKey_modulus_polyTime hp)
    (encEvaluationKey_key_polyTime he) (encSecretKey_factors_polyTime hfinal.fst' hfinal.snd')

noncomputable def keyGenAfterFactors (transition : KeyGenTransitionInput → ProbComp KeyGenTransition)
    (s : KeyGenState) : ProbComp Keys := do
  let bits ← keyGenBits s
  let trans ← keyGenTransitions transition s
  pure (keyGenFinish s bits trans)

theorem isPPTOn_keyGenAfterFactors
    {transition : KeyGenTransitionInput → ProbComp KeyGenTransition}
    (htransition : IsPPTOn encKeyGenTransitionInput encKeyGenTransition transition) :
    IsPPTOn encKeyGenState encKeys (keyGenAfterFactors transition) := by
  have htrans := (isPPTOn_keyGenTransitions htransition).preprocess
    (fst encKeyGenState (encList (encList encNat)))
  unfold keyGenAfterFactors
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    isPPTOn_keyGenBits.bind_with
      (second := fun s bits => keyGenFinish s bits <$> keyGenTransitions transition s)
      (htrans.map_with (f := fun (p : StateBits) trs => keyGenFinish p.1 p.2 trs)
        polyTime_keyGenFinish)

end LevelledHE.Lib.EfficiencyAlt

end
