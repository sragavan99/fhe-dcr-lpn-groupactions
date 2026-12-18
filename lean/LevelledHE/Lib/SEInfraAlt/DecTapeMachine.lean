module

public import LevelledHE.Lib.SEInfraAlt.DecCoinKeys
public import LevelledHE.Lib.SEInfraAlt.RangeMachine
import LevelledHE.Sanity.Chain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import Cslib.Foundations.Control.Monad.IsMonadHom.List

@[expose] public section

namespace LevelledHE.Lib.SEInfraAlt

open Cslib Cslib.Encoding Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The complete list of raw range draws for one decryption polynomial. -/
def seDecTape (lam : ℕ) : SE.DrawComp (List ℕ) :=
  let π := (SE.params lam).toTransitionParams
  (SE.decCoinKeys π).mapM fun k => SE.drawRange π.t k.2.1

theorem seDecTape_eq_mapM (lam : ℕ) :
    seDecTape lam =
      ((SE.decCoinKeys (SE.params lam).toTransitionParams).map fun k => k.2.1).mapM
        (SE.drawRange (SE.params lam).t) := by
  rw [List.mapM_map]
  rfl

theorem seDrawDecCoins_eq (lam : ℕ) :
    SE.drawDecCoins (SE.params lam).toTransitionParams =
      SE.decCoinsOf (SE.params lam).toTransitionParams <$> seDecTape lam := by
  simp only [SE.drawDecCoins, seDecTape, map_eq_bind_pure_comp]
  rfl

/-- Strict sampling clock for the whole common decryption-polynomial tape. -/
theorem isPPTOn_seDecTape :
    IsPPTOn encUnary SE.encSECoins (fun lam => (seDecTape lam).run) := by
  have hproj := (snd encNat (encProd encNat encNat)).fst'
  have hmoduli := hproj.map.comp seDecCoinKeys_polyTime
  exact (isPPTOn_seDrawRangeList.preprocess (readParamsT_unary.prod hmoduli)).congr
    fun lam => by rw [seDecTape_eq_mapM]; rfl

/-- The capped tape sampler always returns the correct number of in-range values. -/
theorem seDecTape_supported {lam : ℕ} {coins : List ℕ}
    (h : coins ∈ (ProbComp.eval (seDecTape lam).run).support) :
    SE.DecCoinsInRange (SE.params lam).toTransitionParams coins := by
  rw [seDecTape_eq_mapM] at h
  let π := (SE.params lam).toTransitionParams
  let ks := SE.decCoinKeys π
  have hr : ∀ m ∈ ks.map (fun k => k.2.1), 0 < m := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    exact (SEParams.prime_mem_R_atV (logLam lam) (seDecCoinKeys_R_mem hk)).1.pos
  have hrel := seDrawRangeList_support hr h
  have hlen : coins.length = ks.length := hrel.length_eq.trans (List.length_map _)
  refine ⟨hlen, fun i hi => ?_⟩
  have hc : i < coins.length := hlen.symm ▸ hi
  have hm : i < (ks.map fun k => k.2.1).length := by simpa only [List.length_map] using hi
  rw [List.getD_eq_getElem _ _ hc]
  simpa only [List.getElem_map] using Sanity.Chain.forall₂_getElem hrel i hc hm

end LevelledHE.Lib.SEInfraAlt

end
