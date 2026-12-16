module

public import LevelledHE.Lib.GSecurity.View
public import LevelledHE.Lib.GInfraAlt.LevelledKeyCodec
public import LevelledHE.Lib.GLevelled.ActionCount
public import LevelledHE.Lib.GLevelled.Circuit
public import LevelledHE.Defs.G.LevelledEfficiency

@[expose] public section

namespace LevelledHE.Lib.GLevelled

open G Cslib Cslib.Probability
open P2 (BooleanCircuit)
open Lib.GSecurity Lib.GInfraAlt

theorem cappedKey_support_width {b L : ℕ} (F : ActionFamily) (D : GroupAction b)
    (grid : Grid) (r : (Fin (L + 1) → ℕ) × LevelledKeyData L grid.dictionaryList.length (List Bool))
    (hr : r ∈ (ProbComp.eval (sampleLevelledKey grid L
      (cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)))).support) :
    (∀ i, (r.2.levels i).1.length = D.pointBits ∧ (r.2.levels i).2.length = D.pointBits) ∧
      (∀ i j, (r.2.pairs i j).1.length = D.pointBits ∧ (r.2.pairs i j).2.length = D.pointBits) := by
  simp only [sampleLevelledKey, OracleComp.replicateFin_eq_pi, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
  obtain ⟨levels, hlevels, pairs, hpairs, rfl⟩ := hr
  let M := cappedLevelledActions F b D.pp D.order D.pointBits (D.pointWord D.basePoint)
  let pair (i : Fin L) (j : Fin grid.dictionaryList.length) :=
    M.pair (levels i.succ).2 (monomialBit (levels i.castSucc).1 (grid.dictionaryList.get j))
  constructor
  · intro i
    exact cappedLevel_support_width F D (levels i)
      ((ProbComp.mem_support_pi_iff (fun _ : Fin (L + 1) => M.level) levels).1 hlevels i)
  · intro i j
    have hi := (ProbComp.mem_support_pi_iff (fun i => OracleComp.pi (pair i)) pairs).1 hpairs i
    exact cappedPair_support_width F D _ _ _
      ((ProbComp.mem_support_pi_iff (pair i) (pairs i)).1 hi j)

theorem levelledKeyLaw_cases (F : ActionFamily) (p : Params) (L : ℕ) (keys : P2.QuantumKeys)
    (hkeys : keys ∈ ((levelledScheme F).keyLaw p.lam L).support) :
    keys = levelledFailureKeys p.b ∨
      ∃ (D : GroupAction p.b) (data : LevelledKeyData L p.dictionaryList.length (List Bool))
        (secret : ℕ), F.ValidDescription D ∧
        (∀ i, (data.levels i).1.length = D.pointBits ∧ (data.levels i).2.length = D.pointBits) ∧
        (∀ i j, (data.pairs i j).1.length = D.pointBits ∧ (data.pairs i j).2.length = D.pointBits) ∧
        keys = levelledKeyWords p.b D.pp id data secret := by
  change keys ∈ (ProbComp.eval (levelledKeyGen F p L)).support at hkeys
  simp only [levelledKeyGen, ProbComp.eval_bind, PMF.mem_support_bind_iff] at hkeys
  obtain ⟨pp | pp, hpp, hk⟩ := hkeys
  · exact Or.inl ((PMF.mem_support_pure_iff _ _).mp hk)
  · obtain ⟨D, hDesc⟩ := (F.descriptionSupport _ _).mp hpp
    have hDWord := F.descriptionWord _ _ _ hDesc
    subst pp
    have hInspect := F.inspectSpec _ _ _ hDesc
    simp only [levelledKeyGenWithDescription, hInspect, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
    obtain ⟨⟨secrets, data⟩, hs, hkey⟩ := hk
    have hwidth := cappedKey_support_width F D p.grid (secrets, data) hs
    exact Or.inr ⟨D, data, secrets (Fin.last L), hDesc, hwidth.1, hwidth.2, hkey⟩

theorem levelledKeyLaw_secret_width (F : ActionFamily) (p : Params) (L : ℕ) (keys : P2.QuantumKeys)
    (hkeys : keys ∈ ((levelledScheme F).keyLaw p.lam L).support) :
    keys.secretKey.length = p.b := by
  rcases levelledKeyLaw_cases F p L keys hkeys with rfl | ⟨D, data, secret, _, _, _, rfl⟩
  · exact List.length_replicate
  · simp only [levelledKeyWords, writeBits, List.length_ofFn]

theorem levelledOperationBound_proved (F : ActionFamily) : LevelledOperationBound F := by
  intro lam L C keys hkeys inputs
  let p := G.params lam
  let sigma := (levelledNodes C L).length
  let count := p.nuIn sigma
  let laneWidth := evalLaneQubits p.grid (F.pointBits p.b) p.J p.v (levelledSelectionBits p sigma)
  change sigma ≤ (L + 1) * C.size ∧
    (levelledEval F p keys.evalKey (some C) inputs).procedure.qubits ≤
      sigma * count * laneWidth + p.nu * Nat.log2 count ∧
    (levelledEval F p keys.evalKey (some C) inputs).procedure.program.maxOperations true ≤
       sigma * count * phaseTrialCap p.J p.v
  refine ⟨levelledNodes_length_le C L, ?_⟩
  rcases levelledKeyLaw_cases F p L keys hkeys with rfl | ⟨D, data, secret, hD, hl, hp, rfl⟩
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · have hDepth := readLevelledEvalKey_depth_of_lengths D id data hl hp
    change (readLevelledEvalKey p.b p.dictionaryList.length
      (levelledKeyWords p.b D.pp id data secret).evalKey).map RawLevelledKey.depth = some L at hDepth
    unfold levelledEval
    cases hread : readLevelledEvalKey p.b p.dictionaryList.length
        (levelledKeyWords p.b D.pp id data secret).evalKey with
    | none => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
    | some key =>
      have hL : key.depth = L := Option.some.inj (by simpa only [hread, Option.map_some] using hDepth)
      dsimp only
      by_cases hfmt : key.pp.length = F.descriptionBits p.b ∧
          key.description.pointBits = F.pointBits p.b ∧
          C.depth ≤ key.depth ∧ C.1 = inputs.length
      · rw [ite_eq_left hfmt]
        refine ⟨?_, ?_⟩
        · change
            (levelledEvaluation p C key.description.order key.data inputs).qubits ≤
              sigma * count * laneWidth + p.nu * Nat.log2 count
          simp only [levelledEvaluation, hL, hfmt.2.1, sigma, count, laneWidth, le_refl]
        · change ((bundleWord ∘ Prod.snd) <$>
            (levelledEvaluation p C key.description.order key.data inputs).program
            ).maxOperations true ≤ sigma * count * phaseTrialCap p.J p.v
          have bound : ActionCount ((levelledNodes C key.depth).length *
              p.nuIn (levelledNodes C key.depth).length * phaseTrialCap p.J p.v)
              ((bundleWord ∘ Prod.snd) <$>
                (levelledEvaluation p C key.description.order key.data inputs).program) :=
            (levelledEvaluation_actionCount p C key.description.order key.data inputs).map _
          exact bound.2.trans (by simp only [hL, sigma, count, le_refl])
      · rw [ite_eq_right hfmt]
        exact ⟨Nat.zero_le _, Nat.zero_le _⟩

end LevelledHE.Lib.GLevelled
end
