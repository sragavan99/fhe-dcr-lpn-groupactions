module

public import LevelledHE.Lib.GClosed.Stages
public import LevelledHE.Lib.GReadAlt.TableTrace
public import LevelledHE.Lib.GSecurityAlt.KeyGenPreparation
public import LevelledHE.Lib.GSetupAlt.DecMachine

@[expose] public section

namespace LevelledHE.Lib.GCycleAlt
set_option maxRecDepth 1024
set_option maxHeartbeats 20000

open G Cslib Turing.MultiTapeTM ComputableInPolyTime
open Lib.GClosed Lib.GSetupAlt

theorem closedParams_dictCount_unary :
    ComputableInPolyTime (fun lam => (G.params lam).dictionaryList.length) encUnary encUnary := by
  refine (length_list' Lib.GSecurityAlt.paramsMasks_polyTime).of_enc_eq fun lam => ?_
  simp only [Lib.GSecurityAlt.paramsMasks_eq, List.length_map]

private theorem closedParams_v_unary :
    ComputableInPolyTime (fun lam => (G.params lam).v) encUnary encUnary :=
  (unary_clog_const 2).comp (unary_add' id' (const 2))

theorem closedParams_nuIn_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ => (G.params x.1).nuIn x.2) (encProd encUnary encUnary) encUnary := by
  have hv := closedParams_v_unary.comp (fst encUnary encUnary)
  have hn := snd encUnary encUnary
  have hlog := (unary_clog_const 2).comp (unary_add' hn (const 2))
  have hbase := unary_mul' (const (2 ^ 16)) (unary_add' (unary_add' ((unary_pow 2).comp hv) (const 1)) hlog)
  exact binary_to_unary_bounded (binary_two_pow.comp ((unary_clog_const 2).comp hbase))
    (unary_mul' (const 2) (unary_add' hbase (const 1))) (fun x => Nat.two_pow_clog_two_le _)

theorem closedLaneCapacity_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ => closedLaneCapacity (G.params x.1) x.2)
      (encProd encUnary encUnary) encUnary :=
  unary_max' (params_nu_unary.comp (fst encUnary encUnary)) closedParams_nuIn_unary

theorem closedSelectionCapacity_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ => closedSelectionCapacity (G.params x.1) x.2)
      (encProd encUnary encUnary) encUnary := by
  have he : (fun x : ℕ × ℕ => closedSelectionCapacity (G.params x.1) x.2) =
      fun x => (2 * 201) * Nat.log 2 (closedLaneCapacity (G.params x.1) x.2) := by
    funext x
    exact congrArg (fun n => (2 * 201) * n) Nat.log2_eq_log_two
  rw [he]
  exact unary_mul' (const (2 * 201)) (unary_log_two.comp closedLaneCapacity_unary)

/-- The lane count at a numeric stage position. -/
def closedLaneCountAt (p : Params) (stages u : ℕ) : ℕ :=
  if u + 1 = stages then p.nu else p.nuIn stages

theorem closedLaneCountAt_eq (p : Params) {stages : ℕ} (u : Fin stages) :
    closedLaneCountAt p stages u.val = closedLaneCount p u := rfl

theorem closedLaneCountAt_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => closedLaneCountAt (G.params x.1) x.2.1 x.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  have hx := id' (encIn := encProd encUnary (encProd encUnary encUnary))
  have hlast := (unary_add' hx.snd'.snd' (const 1)).decide_eq' hx.snd'.fst'
  have hν := params_nu_unary.comp hx.fst'
  have hin := closedParams_nuIn_unary.comp (hx.fst'.prod hx.snd'.fst')
  have he (x : ℕ × ℕ × ℕ) : closedLaneCountAt (G.params x.1) x.2.1 x.2.2 =
      (if decide (x.2.2 + 1 = x.2.1) = true then (G.params x.1).nu else (G.params x.1).nuIn x.2.1) :=
    if_congr (Iff.of_eq decide_eq_true_eq.symm) rfl rfl
  rw [funext he]
  exact ite' hlast hν hin

private theorem closedPhaseQubits_unary :
    ComputableInPolyTime
      (fun x : ℕ × ℕ => phaseQubits (G.params x.1).b x.2 (G.params x.1).J (G.params x.1).v
        (max 1 (G.params x.1).dictionaryList.length))
      (encProd encUnary encUnary) encUnary := by
  have hlam := fst encUnary encUnary
  have hb := params_b_unary.comp hlam
  have hw := snd encUnary encUnary
  have hv := closedParams_v_unary.comp hlam
  have hm := closedParams_dictCount_unary.comp hlam
  have hJ : ComputableInPolyTime (fun x : ℕ × ℕ => (G.params x.1).J) (encProd encUnary encUnary) encUnary :=
    by
      rw [show (fun x : ℕ × ℕ => (G.params x.1).J) =
        (fun x : ℕ × ℕ => (G.params x.1).dictionaryList.length) from
          funext fun x => (Lib.GRead.dictionaryList_length (G.params x.1).grid).symm]
      exact hm
  have hattempt := unary_add' (unary_add' hb (const 1)) (unary_add' hb (const 1))
  have hcore := unary_add' (const 1) (unary_add' (unary_add' hb hw) hw)
  have htests := unary_add' (unary_add' (const 1) hb) (unary_add' (unary_mul' (const 4) hb) (const 8))
  have htrial := unary_add' hcore (unary_add' (unary_mul' ((unary_pow 2).comp hb) hattempt) htests)
  have hcap := unary_mul' (unary_mul' (const (2 ^ 21)) hJ)
    (unary_add' ((unary_pow 2).comp hv) (const 1))
  exact unary_add' (const 1) (unary_mul' (unary_max' (const 1) hm) (unary_mul' hcap htrial))

private theorem closedCoinQubits_unary :
    ComputableInPolyTime (fun lam => laneCoinQubits (G.params lam).grid) encUnary encUnary := by
  have htable : ComputableInPolyTime (fun b => laneTablesQubits b (Grid.mk b).primes) encUnary encUnary :=
    Lib.GReadAlt.laneTablesQubits_unary.comp (id'.prod gridPrimes_unary)
  have hcoins : ComputableInPolyTime (fun b => laneCoinQubits (Grid.mk b)) encUnary encUnary :=
    unary_add' htable (const 2)
  exact hcoins.comp params_b_unary

theorem closedSlotWidth_unary :
    ComputableInPolyTime (fun x : ℕ × ℕ × ℕ => closedSlotWidth (G.params x.1) x.2.1 x.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  let enc := encProd encUnary (encProd encUnary encUnary)
  have hx := id' (encIn := enc)
  have hsel := closedSelectionCapacity_unary.comp (hx.fst'.prod hx.snd'.snd')
  have hphase := closedPhaseQubits_unary.comp (hx.fst'.prod hx.snd'.fst')
  have hcoin := closedCoinQubits_unary.comp hx.fst'
  change ComputableInPolyTime (fun x : ℕ × ℕ × ℕ =>
    closedSelectionCapacity (G.params x.1) x.2.2 +
      (phaseQubits (G.params x.1).b x.2.1 (G.params x.1).J (G.params x.1).v
        (max 1 (G.params x.1).dictionaryList.length) + laneCoinQubits (G.params x.1).grid)) enc encUnary
  exact unary_add' hsel (unary_add' hphase hcoin)

/-- The first wire of a lane in its closed evaluator stage. -/
def closedSlotBase (p : Params) (width stages u i : ℕ) : ℕ :=
  (u * closedLaneCapacity p stages + i) * closedSlotWidth p width stages

theorem closedSlotWires_val {stages cap slot : ℕ} (u : Fin stages) (i : Fin cap) (w : Fin slot) :
    ((P2.blockWires (finProdFinEquiv (u, i))) w).val =
      (u.val * cap + i.val) * slot + w.val := by
  change (finProdFinEquiv (finProdFinEquiv (u, i), w)).val = _
  rw [finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  ac_rfl

theorem closedSlotBase_unary :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ × ℕ × ℕ => closedSlotBase (G.params x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))) encUnary := by
  have hx := id' (encIn := encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary))))
  have hlam := hx.fst'
  have ht := hx.snd'.snd'
  have hcap := closedLaneCapacity_unary.comp (hlam.prod ht.fst')
  have hslot := closedSlotWidth_unary.comp (hlam.prod (hx.snd'.fst'.prod ht.fst'))
  exact unary_mul' (unary_add' (unary_mul' ht.snd'.fst' hcap) ht.snd'.snd') hslot

set_option maxHeartbeats 60000 in
theorem closedStageQubits_unary :
    ComputableInPolyTime
      (fun x : ℕ × ℕ × ℕ => x.2.2 * closedLaneCapacity (G.params x.1) x.2.2 *
        closedSlotWidth (G.params x.1) x.2.1 x.2.2)
      (encProd encUnary (encProd encUnary encUnary)) encUnary := by
  have hlam := fst encUnary (encProd encUnary encUnary)
  have hs := (snd encUnary (encProd encUnary encUnary)).snd'
  have hcap := closedLaneCapacity_unary.comp (hlam.prod hs)
  have hslots := unary_mul' hs hcap
  exact unary_mul' hslots closedSlotWidth_unary

end LevelledHE.Lib.GCycleAlt

end
