module

public import LevelledHE.Lib.Efficiency.ParameterInput
public import LevelledHE.Lib.TransitionParamsAlt.KeyGenTransitionPrimeData
import LevelledHE.Lib.Efficiency.PrimeEndpoint
import LevelledHE.Lib.Efficiency.FieldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-! Convert the transition dimensions from the binary parameter table to bounded unary counts. -/

/-! Adapted from the first version’s `Lib/EfficiencyAlt/KeyGenTransitionParameters.lean`. -/

@[expose] public section

namespace LevelledHE.Lib.TransitionParamsAlt

open Cslib Turing.MultiTapeTM
open Efficiency (unary_of_polyBounded)

private abbrev encTransitionPrimeBinary : TransitionPrime ↪ List Bool :=
  encProd encNat (encProd encNat encNat)

private theorem transitionPrime_eta (p : TransitionPrime) : p = (p.1, p.2.1, p.2.2) := by
  rcases p with ⟨r, d, k⟩
  rfl

private theorem polyTime_transitionPrime_prod {α : Type} {encIn : α ↪ List Bool}
    {row : α → TransitionPrime}
    (hr : ComputableInPolyTime (fun a => (row a).1) encIn encUnary)
    (hd : ComputableInPolyTime (fun a => (row a).2.1) encIn encUnary)
    (hk : ComputableInPolyTime (fun a => (row a).2.2) encIn encUnary) :
    ComputableInPolyTime row encIn encTransitionPrime :=
  (hr.prod (hd.prod hk)).of_enc_eq (fun a => congrArg encTransitionPrime (transitionPrime_eta (row a)))

private theorem polyTime_transitionPrimeAt_binary :
    ComputableInPolyTime (fun p : ParamTable × ℕ => transitionPrimeAt p.1 p.2)
      (encProd encParamTable encNat) encTransitionPrimeBinary := by
  let encIn := encProd encParamTable encNat
  have ht := ComputableInPolyTime.fst encParamTable encNat
  have hidx := ComputableInPolyTime.snd encParamTable encNat
  have hr : ComputableInPolyTime (fun p : ParamTable × ℕ => p.1.Rlist.getD p.2 0)
      encIn encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (encParamTable_Rlist_polyTime ht) hidx
  have hd : ComputableInPolyTime (fun p : ParamTable × ℕ => p.1.d.getD p.2 0)
      encIn encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0
      (encParamTable_d_polyTime ht) hidx
  have hlog : ComputableInPolyTime (fun p : ParamTable × ℕ => p.1.tauLog.getD p.2 0)
      encIn encIntBin :=
    ComputableInPolyTime.listGetD_binary (encA := encIntBin) 0
      (encParamTable_tauLog_polyTime ht) hidx
  have hk : ComputableInPolyTime (fun p : ParamTable × ℕ => (-(p.1.tauLog.getD p.2 0)).toNat)
      encIn encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp hlog)
  exact hr.prod (hd.prod hk)

private theorem polyTime_transitionPrimeAt (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun p : ℕ × ℕ => transitionPrimeAt (S.paramTable p.1) p.2)
      (encProd encUnary encNat) encTransitionPrime := by
  let encIn := encProd encUnary encNat
  let row := fun p : ℕ × ℕ => transitionPrimeAt (S.paramTable p.1) p.2
  have hsize : ComputableInPolyTime (Prod.fst : ℕ × ℕ → ℕ) encIn encUnary :=
    ComputableInPolyTime.fst encUnary encNat
  have hidx := ComputableInPolyTime.snd encUnary encNat
  have htable := h.comp hsize
  have hrow := polyTime_transitionPrimeAt_binary.comp (htable.prod hidx)
  have hbin : ComputableInPolyTime row encIn encTransitionPrimeBinary :=
    hrow.of_enc_eq (fun _ => rfl)
  have hr : ComputableInPolyTime (fun p => (row p).1) encIn encNat :=
    (ComputableInPolyTime.fst encNat (encProd encNat encNat)).comp hbin
  have hd : ComputableInPolyTime (fun p => (row p).2.1) encIn encNat :=
    ((ComputableInPolyTime.snd encNat (encProd encNat encNat)).fst').comp hbin
  have hk : ComputableInPolyTime (fun p => (row p).2.2) encIn encNat :=
    ((ComputableInPolyTime.snd encNat (encProd encNat encNat)).snd').comp hbin
  let dim := fun n => (S.prm n).nstar + (S.prm n).Rlist.length
  have hDim : PolynomiallyBounded dim :=
    (Efficiency.polynomiallyBounded_nstar S).add (Efficiency.polynomiallyBounded_Rlist_length S)
  have hrBound : PolyBounded (Prod.fst : ℕ × ℕ → ℕ) (fun p => (row p).1) :=
    ⟨fun n => 2 * (S.prm n).y', (PolynomiallyBounded.const 2).mul (Efficiency.polynomiallyBounded_y' S hθ),
      fun p => (transitionPrimeAt_bounds S p.1 p.2).1⟩
  have hdBound : PolyBounded (Prod.fst : ℕ × ℕ → ℕ) (fun p => (row p).2.1) :=
    ⟨fun n => 4 * dim n + 1, ((PolynomiallyBounded.const 4).mul hDim).add (PolynomiallyBounded.const 1),
      fun p => (transitionPrimeAt_bounds S p.1 p.2).2.1⟩
  have hkBound : PolyBounded (Prod.fst : ℕ × ℕ → ℕ) (fun p => (row p).2.2) :=
    ⟨fun n => ⌈(S.delta' : ℝ)⌉₊ * dim n, (PolynomiallyBounded.const _).mul hDim,
      fun p => (transitionPrimeAt_bounds S p.1 p.2).2.2⟩
  have hru := unary_of_polyBounded hr hsize hrBound
  have hdu := unary_of_polyBounded hd hsize hdBound
  have hku := unary_of_polyBounded hk hsize hkBound
  exact polyTime_transitionPrime_prod (row := row) hru hdu hku

private theorem polyTime_transitionPrimes_of_length {α : Type} {encIn : α ↪ List Bool}
    (table : α → ParamTable)
    (hlen : ComputableInPolyTime (fun a => (table a).Rlist.length) encIn encUnary)
    (hrow : ComputableInPolyTime (fun p : α × ℕ => transitionPrimeAt (table p.1) p.2)
      (encProd encIn encNat) encTransitionPrime) :
    ComputableInPolyTime (fun a => transitionPrimes (table a)) encIn (encList encTransitionPrime) := by
  have hindices := ComputableInPolyTime.range_binary.comp hlen
  have hmap := ComputableInPolyTime.mapWithInput (f := fun a i => transitionPrimeAt (table a) i)
    hindices hrow
  exact hmap.of_enc_eq (fun _ => by dsimp only [transitionPrimes, Function.comp_def])

/-- Produce the ordered transition-prime data with all three fields in unary. -/
theorem polyTime_transitionPrimes (S : LevelledSetup) (hθ : 0 ≤ S.theta)
    (h : ComputableInPolyTime S.paramTable encUnary encParamTable) :
    ComputableInPolyTime (fun lam => transitionPrimes (S.paramTable lam))
      encUnary (encList encTransitionPrime) := by
  have hlen : ComputableInPolyTime (fun lam => (S.paramTable lam).Rlist.length) encUnary encUnary :=
    ComputableInPolyTime.length_list' (encParamTable_Rlist_polyTime h)
  exact polyTime_transitionPrimes_of_length S.paramTable hlen (polyTime_transitionPrimeAt S hθ h)

end LevelledHE.Lib.TransitionParamsAlt

end
