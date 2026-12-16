module

public import LevelledHE.Defs.G.LevelledEfficiency
public import LevelledHE.Defs.G.Gate
import LevelledHE.Lib.GSetupAlt.DecMachine
import LevelledHE.Lib.GSetupAlt.GridMachine
import LevelledHE.Lib.GSecurity.Bounds
public import LevelledHE.Lib.GInfraAlt.GateDictionary
import LevelledHE.Lib.Efficiency.ParameterInput
import LevelledHE.Proofs.lem_g_params

@[expose] public section

namespace LevelledHE.Lib.GSecurityAlt

open Cslib Cslib.Probability LevelledHE.G
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open Lib.GSetupAlt (params_b_unary gridG_binary gridJ_binary)

private theorem paramsJ_unary :
    ComputableInPolyTime (fun lam => (G.params lam).J) encUnary encUnary :=
  Lib.Efficiency.unary_of_polyBounded (gridJ_binary.comp params_b_unary) id'
    (PolyBounded.of_polynomiallyBounded (fun lam : ℕ => lam)
      (Lib.GSecurity.dictionarySize_polynomiallyBounded LevelledHE.lem_g_params))

def dictionaryFrom (b degree cap : ℕ → ℕ) (lam : ℕ) : List ℕ :=
  Lib.GInfraAlt.gridDictionaryMasks (b lam) (degree lam) (cap lam)

private theorem dictionaryFrom_polyTime {b degree cap : ℕ → ℕ}
    (hb : ComputableInPolyTime b encUnary encUnary)
    (hd : ComputableInPolyTime degree encUnary encNat)
    (hc : ComputableInPolyTime cap encUnary encUnary) :
    ComputableInPolyTime (dictionaryFrom b degree cap) encUnary (encList encNat) :=
  Lib.GInfraAlt.polyTime_gridDictionaryMasks.comp (hb.prod (hd.prod hc))

def paramsGrid (lam : ℕ) : Grid := (G.params lam).grid

def paramsMasks : ℕ → List ℕ :=
  dictionaryFrom (fun lam => (paramsGrid lam).b) (fun lam => (paramsGrid lam).g)
    (fun lam => (paramsGrid lam).J)

private theorem dictionaryFrom_eq (grid : ℕ → Grid) (lam : ℕ) :
    dictionaryFrom (fun lam => (grid lam).b) (fun lam => (grid lam).g)
      (fun lam => (grid lam).J) lam = (grid lam).dictionaryList.map monomialMask :=
  Lib.GInfraAlt.gridDictionaryMasks_eq (grid lam) (grid lam).J le_rfl

theorem paramsMasks_eq (lam : ℕ) :
    paramsMasks lam = (G.params lam).dictionaryList.map monomialMask := dictionaryFrom_eq paramsGrid lam

private theorem paramsDegree_polyTime :
    ComputableInPolyTime (fun lam => (paramsGrid lam).g) encUnary encNat :=
  gridG_binary.comp params_b_unary

theorem paramsMasks_polyTime :
    ComputableInPolyTime paramsMasks encUnary (encList encNat) :=
  dictionaryFrom_polyTime
    (b := fun lam => (paramsGrid lam).b) (degree := fun lam => (paramsGrid lam).g)
    (cap := fun lam => (paramsGrid lam).J)
    params_b_unary paramsDegree_polyTime paramsJ_unary

theorem setup_isPPTOn (F : ActionFamily) :
    IsPPTOn encUnary (encSilentOption encBits) F.setup := by
  obtain ⟨P, T, hmachine, htime⟩ := F.setupTime
  apply isPPTOn_iff_exists_polyBounded_computesInTimeOn.mpr
  have hP : PolyBounded (fun b : ℕ => b) P.eval :=
    PolyBounded.of_polynomiallyBounded _ (PolynomiallyBounded.polynomial_eval P)
  have hT : PolyBounded (fun b : ℕ => b) T := hP.mono fun b => htime b b rfl
  exact ⟨T, by simpa only [encUnary_apply, List.length_replicate] using hT, hmachine⟩

end LevelledHE.Lib.GSecurityAlt

end
