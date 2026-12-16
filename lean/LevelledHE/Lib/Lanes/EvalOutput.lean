module

public import LevelledHE.Lib.Lanes.EvalTails
public import LevelledHE.Lib.Lanes.KeyEncryption
public import LevelledHE.Lib.Lanes.KeySupport
public import LevelledHE.Lib.Main.ConstantCorrect
import LevelledHE.Lib.Paillier.Algebra
import CslibFrontier.Probability.PMF.EventCalculus

/-! Connecting the final bundle vote to the actual written word and decryption. -/

@[expose] public section

namespace LevelledHE.Lib.Lanes

open Cslib Cslib.Circuits Cslib.Probability

private theorem decExpOfFactors_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    decExpOfFactors p q = decExpOne (p * q) := by
  rw [decExpOfFactors, decExpOne, decExp, Nat.totient_mul ((Nat.coprime_primes hp hq).2 hne),
    Nat.totient_prime hp, Nat.totient_prime hq, Int.cast_one, one_mul]

/-- Dec's natural-number computation agrees with decoding the corresponding residue. -/
theorem laneBit_eq_decodedBit (paillier : Statements.lem_paillier) {t p q : ℕ}
    (ht : 3 ≤ t) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hN : IsModulus t (p * q))
    (c : ℕ) : laneBit (p * q) (decExpOfFactors p q) c = decodedBit (p * q) c := by
  classical
  let N := p * q
  have hpos : 0 < N := Nat.mul_pos hp.pos hq.pos
  let _ : NeZero N := ⟨hpos.ne'⟩
  have hP := paillier t N ht hN
  change laneBit N (decExpOfFactors p q) c = decodedBit N c
  rw [laneBit, decExpOfFactors_eq hp hq hne]
  by_cases hc : Nat.Coprime c N
  · let u : (ZMod (N ^ 2))ˣ := ZMod.unitOfCoprime c (hc.pow_right 2)
    have hu : (u : ZMod (N ^ 2)) = (c : ZMod (N ^ 2)) := ZMod.coe_unitOfCoprime _ _
    obtain ⟨m, hm, _⟩ := hP.2.1 u
    have hd := ((hP.2.2.1 u m hm).2.2)
    rw [ite_eq_left hc, ← hu, ← Units.val_pow_eq_pow_val, hd, decodedBit,
      Lib.Paillier.plaintext_eq_of_isPlaintext hP.1 hm]
    have hquot : (1 + N * m - 1) / N = m := by
      rw [Nat.add_comm 1, Nat.add_sub_cancel, Nat.mul_comm, Nat.mul_div_cancel _ hpos]
    rw [hquot]
  · have hno : ¬ ∃ m, IsPlaintext N (c : ZMod (N ^ 2)) m := by
      rintro ⟨m, _, ρ, hρ, hr⟩
      apply hc
      apply (Nat.coprime_pow_right_iff (by decide : 0 < 2) c N).mp
      apply (ZMod.isUnit_iff_coprime c (N ^ 2)).mp
      rw [hr]
      exact ((Cslib.Crypto.Paillier.oneAddUnit N).isUnit.pow m).mul (hρ.pow N)
    rw [ite_eq_right hc, decodedBit, plaintext, dite_eq_right hno]
    have h₄ : 4 ≤ N := Nat.mul_le_mul hp.two_le hq.two_le
    exact (decide_eq_false (by omega : ¬ ((N + 3) / 4 ≤ 0 ∧ 0 ≤ 3 * N / 4))).symm

private theorem final_lane_lt (S : LevelledSetup) (lam k : ℕ) (ek : EvalKey)
    (hpos : 0 < ek.boundary.getD (k + 1) 0)
    (hend : ∀ h, h + 1 = (S.prm lam).Gamma →
      (layerTransition ek k h).N' = ek.boundary.getD (k + 1) 0)
    (ty : NodeType) (ops : List (List ℕ)) {c : ℕ}
    (hc : c ∈ (ProbComp.eval (DrawComp.run (S.lane lam ek k ty ops))).support) :
    c < ek.boundary.getD (k + 1) 0 ^ 2 := by
  rw [Sanity.Samplers.support_run] at hc
  simp only [LevelledSetup.lane, laneRun, OracleComp.mem_supportWith_bind_iff,
    OracleComp.supportWith_pure, Set.mem_singleton_iff] at hc
  obtain ⟨sel, _, coins, _, rfl⟩ := hc
  let π := S.tp lam
  let keys := fun h => (layerTransition ek k h).toPublic π
  let M := ek.boundary.getD k 0
  let t := (S.prm lam).t
  let lists := sel.flatten.map fun n => List.ofFn fun i : Fin (4 * t) =>
    squarings M (n : ZMod (M ^ 2)) i
  let C := match ty with
    | .nand => S.nandGen (t, M, lists)
    | .ident => S.identGen (t, M, lists)
  let cs := ek.keyBits.getD k []
  change (runSlots keys C cs coins (S.prm lam).Gamma).getD 0 0 < _
  obtain ⟨h, hh⟩ := Nat.exists_eq_succ_of_ne_zero (gamma_pos S.alpha S.theta S.delta' lam).ne'
  change (S.prm lam).Gamma = h + 1 at hh
  have he : (keys h).N' = ek.boundary.getD (k + 1) 0 := hend h hh.symm
  have hne : NeZero ((keys h).N' ^ 2) := ⟨by rw [he]; exact pow_ne_zero _ hpos.ne'⟩
  let _ := hne
  rw [hh, runSlots]
  by_cases hz : 0 < (C.layers.getD h []).length
  · have hmap : 0 < ((C.layers.getD h []).mapIdx (fun i g =>
        slotOutput (keys h) (g.toSlot (runSlots keys C cs coins h)) (coins h i))).length := by
      simpa only [List.length_mapIdx] using hz
    rw [List.getD_eq_getElem _ _ hmap, List.getElem_mapIdx]
    rw [← he]
    exact ZMod.val_lt _
  · have hmap : ((C.layers.getD h []).mapIdx (fun i g =>
        slotOutput (keys h) (g.toSlot (runSlots keys C cs coins h)) (coins h i))).length ≤ 0 := by
      simpa only [List.length_mapIdx] using Nat.le_of_not_gt hz
    rw [List.getD_eq_default _ _ hmap]
    exact pow_pos hpos _

private theorem mem_final_bundle_lt (S : LevelledSetup) (lam k : ℕ) (ek : EvalKey)
    (hpos : 0 < ek.boundary.getD (k + 1) 0)
    (hend : ∀ h, h + 1 = (S.prm lam).Gamma →
      (layerTransition ek k h).N' = ek.boundary.getD (k + 1) 0)
    {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (cs : List (List Bool)) (hdepth : C.depth ≤ k + 1)
    {bs : Wire ℓ C.size → List ℕ}
    (hbs : bs ∈ (ProbComp.eval (DrawComp.run (S.evalLayers lam ek (k + 1) C cs (k + 1)))).support)
    (c : ℕ) (hc : c ∈ bs (outWire C)) : c < (ek.boundary.getD (k + 1) 0) ^ 2 := by
  rw [eval_run_evalLayers_succ, PMF.mem_support_bind_iff] at hbs
  obtain ⟨prev, _, hw⟩ := hbs
  have hm : bs (outWire C) ∈ ((ProbComp.eval (DrawComp.run (S.evalLayer lam ek (k + 1) C k prev))).map
      (fun f => f (outWire C))).support := by
    rw [PMF.mem_support_map_iff]
    exact ⟨bs, hw, rfl⟩
  rw [evalLayer_map_node S C lam (k + 1) ek k prev (outWire C) (outWire_isNode C hdepth),
    Sanity.Samplers.support_run, LevelledSetup.nodeBundle] at hm
  have hrel := Sanity.Chain.forall₂_of_mem_supportWith_mapM _ _ _ hm
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < (List.range (S.laneCount lam (k + 1) C (outWire C) (k + 1))).length :=
    hrel.length_eq.symm ▸ hi
  have hdraw := Sanity.Chain.forall₂_getElem hrel i hi' hi
  rw [← Sanity.Samplers.support_run] at hdraw
  exact final_lane_lt S lam k ek hpos hend _ _ hdraw

private theorem goodBundle_singleton (N c : ℕ) (b : Bool)
    (h : IsUnit (c : ZMod (N ^ 2)) ∧ decodedBit N c = b) : GoodBundle N [c] b := by
  classical
  rw [goodBundle_iff_filter, List.filter_cons]
  split
  · norm_num [List.filter_nil]
  · rename_i hbad
    exact (hbad (by simpa only [decide_eq_true_eq] using h)).elim

/-- The final bundle error bound transfers to decryption of the word returned by Eval,
including depth zero, where Eval replicates a fresh ciphertext. -/
theorem eval_error_of_tails (paillier : Statements.lem_paillier) (samplers : Statements.lem_samplers)
    (S : LevelledSetup) (lam L : ℕ) (ht : S.Tests lam) (keys : Keys)
    (hk : keys ∈ (ProbComp.eval (DrawComp.run (S.keyGen lam L))).support)
    (ek : EvalKey) (hevk : keys.evk = .key ek)
    {ℓ : ℕ} (C : Circuit nandSignature ℓ 1) (hdepth : C.depth ≤ L)
    (μ : Fin ℓ → Bool) (cs : List (List Bool))
    (henc : ∀ i : Fin ℓ, cs.getD i [] ∈ (ProbComp.eval (DrawComp.run (S.enc lam keys.pk (μ i)))).support)
    (hstep : NodeTails S lam L ek C μ cs) :
    Pr[ProbComp.eval (DrawComp.run (S.eval lam keys.evk ⟨ℓ, C⟩ cs)),
      {c' | S.dec lam keys.sk c' ≠ C.eval nandInterpretation μ 0}] ≤
      2 ^ L * Real.exp (-(nuL lam L : ℝ) / 50) + Real.exp (-((S.prm lam).nu : ℝ) / 4) := by
  have hs := keyDrawSupport_of_mem_keyGen S lam L ht keys ek hevk hk
  obtain ⟨p, q, hsk, hboundary⟩ := hs.secret_key
  obtain ⟨hp, hq, hpq, hmod⟩ := Lib.Main.secret_factors_prime S L lam keys ht hk ek p q hevk hsk
  let N := p * q
  let t := (S.prm lam).t
  let n := (S.prm lam).nu
  change ek.boundary.getD L 0 = N at hboundary
  have ht' : 3 ≤ t := (by decide : 3 ≤ 64).trans ht.t_ge
  have hpos : 0 < N := Nat.mul_pos hp.pos hq.pos
  have hwidth : N ^ 2 < 2 ^ (4 * t) := (paillier t N ht' hmod).2.2.2.2.1
  have hlane (c : ℕ) : laneBit N (decExpOfFactors p q) c = decodedBit N c :=
    laneBit_eq_decodedBit paillier ht' hp hq hpq hmod c
  have he (i : Fin ℓ) := henc i
  simp only [hs.public_key] at he
  have hclean (i : Fin ℓ) := mem_enc samplers paillier S lam ht (hs.boundary_modulus 0 (Nat.zero_le L))
    (μ i) (he i)
  have hinput (i : Fin ℓ) :
      readInputResidue t (ek.boundary.getD 0 0) (cs.getD i []) = natOfBits (cs.getD i []) := by
    rw [readInputResidue, List.take_of_length_le (hclean i).2.2.2.le, Nat.mod_eq_of_lt (hclean i).1]
  rw [hevk, hsk]
  simp only [LevelledSetup.eval, ite_eq_left ht, hs.boundary_length, Nat.add_sub_cancel]
  by_cases hL : L = 0
  · subst L
    rw [ite_eq_left rfl]
    obtain ⟨i, hi⟩ := isNode_zero_input C (outWire_isNode C hdepth)
    rw [hi]
    let word := (List.replicate n (readInputResidue t (ek.boundary.getD 0 0) (cs.getD i []))).flatMap
      (writeBits (4 * t))
    change Pr[ProbComp.eval (DrawComp.run (pure word)), _] ≤ _
    rw [eval_run_eq_evalWith, OracleComp.evalWith_pure, PMF.toOuterMeasure_pure_apply]
    have hci : natOfBits (cs.getD i []) < N ^ 2 := by
      rw [← hboundary]
      exact (hclean i).1
    have hdec : S.dec lam (.factors p q) word = C.eval nandInterpretation μ 0 := by
      dsimp only [word]
      rw [← wireValue_outWire C μ, hi, wireValue_input]
      rw [hinput i, LevelledSetup.dec, ite_eq_left ht, ite_eq_right hpos.ne',
        Sanity.Levelled.lanes_replicate _ _ _ (hci.trans hwidth),
        Sanity.Levelled.majorityBit_replicate _ (by have := Sanity.Levelled.nu_ge S lam; omega),
        hlane, ← hboundary]
      exact (hclean i).2.2.1
    split
    · rename_i hbad
      exact (hbad hdec).elim
    · rw [ENNReal.toReal_zero]
      positivity
  · simp only [ite_eq_right hL, eval_run_eq_evalWith, OracleComp.evalWith_bind, OracleComp.evalWith_pure]
    let law := ProbComp.eval (DrawComp.run (S.evalLayers lam ek L C cs L))
    let word := fun (bs : Wire ℓ C.size → List ℕ) =>
      (List.ofFn fun i : Fin n => (bs (outWire C)).getD i 0).flatMap (writeBits (4 * t))
    rw [← eval_run_eq_evalWith]
    change Pr[law.bind (PMF.pure ∘ word), _] ≤ _
    rw [PMF.bind_pure_comp, PMF.toOuterMeasure_map_apply]
    have hL' : 0 < L := Nat.pos_of_ne_zero hL
    refine (?_ : _ ≤ _).trans (final_majority_error_le S lam L ek C μ cs hdepth hL'
      (fun i => by
        rw [hinput i]
        exact goodBundle_singleton _ _ _ ⟨(hclean i).2.1.1, (hclean i).2.2.1⟩) hstep)
    apply PMF.toOuterMeasure_toReal_mono_on_support
    intro bs hbs hbad
    let B := bs (outWire C)
    have hlen : B.length = n := by
      have h := length_of_mem_evalLayers S C lam L ek cs L bs hbs (outWire C) (outWire_isNode C hdepth)
      rw [ite_eq_right hL, LevelledSetup.laneCount, ite_eq_left ⟨rfl, rfl⟩] at h
      exact h
    have hBwidth (c : ℕ) (hc : c ∈ B) : c < 2 ^ (4 * t) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
      have hend h (hh : h + 1 = (S.prm lam).Gamma) :
          (layerTransition ek k h).N' = ek.boundary.getD (k + 1) 0 := by
        obtain ⟨mask, hm⟩ := hs.transition k (Nat.lt_succ_self _) h (by omega)
        rw [(endpoints_of_mem_drawTransition hm).2, hh, layerModulus, ite_eq_right (lt_irrefl _)]
      exact (mem_final_bundle_lt S lam k ek (by rwa [hboundary]) hend C cs hdepth hbs c hc).trans
        (by rwa [hboundary])
    have hread : (List.ofFn fun i : Fin n => B.getD i 0) = B := by
      apply List.ext_getElem (by simpa only [List.length_ofFn] using hlen.symm)
      intro i hi hj
      rw [List.getElem_ofFn, List.getD_eq_getElem _ _ hj]
    change S.dec lam (.factors p q)
      ((List.ofFn fun i : Fin n => B.getD i 0).flatMap (writeBits (4 * t))) ≠ _ at hbad
    rw [hread, LevelledSetup.dec, ite_eq_left ht, ite_eq_right hpos.ne',
      Sanity.Levelled.lanes_flatMap _ _ B hlen hBwidth] at hbad
    change majorityBit (B.map (decodedBit (ek.boundary.getD L 0))) ≠ C.eval nandInterpretation μ 0
    rw [hboundary, map_decodedBit_nat]
    simpa only [← hlane] using hbad

end LevelledHE.Lib.Lanes

end
