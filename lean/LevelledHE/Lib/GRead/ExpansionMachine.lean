module

public import LevelledHE.Lib.GRead.ExpansionDriver
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

@[expose] public section

namespace LevelledHE.Lib.GRead

open G Cslib Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

private theorem expansionDriverBudget (p : Grid) (hb : 1 ≤ p.b) :
    (expansionCoreMemory p + 2) + expansionDriverWork (gridExpansionHeader p) + 1 ≤
      24 * (2 ^ p.W * p.W) := by
  let size : ℕ := 2 ^ p.W
  let budget := size * p.W
  obtain ⟨hc, hr, hsum⟩ := gridExpansionLimits p hb
  have hu := grid_uBits_pos p hb
  have hw : 1 ≤ p.W := by omega
  have hsize : 1 ≤ size := Nat.one_le_two_pow
  have hb₁ : size ≤ budget := Nat.le_mul_of_pos_right _ hw
  have hb₂ : p.W ≤ budget := Nat.le_mul_of_pos_left _ hsize
  have hb₀ : 1 ≤ budget := hsize.trans hb₁
  have hrow : 2 * p.c * (p.r + 1) + 1 ≤ 3 * p.W := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hrowsWork : size * (2 * p.c * (p.r + 1) + 1) ≤ 3 * budget := calc
    _ ≤ size * (3 * p.W) := Nat.mul_le_mul_left _ hrow
    _ = _ := by dsimp only [budget]; ring
  have hrowsMem : (3 * p.c + (3 * p.c + 1) + 1) * size ≤ 5 * budget := calc
    _ ≤ (5 * p.W) * size := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by dsimp only [budget]; ring
  have hzeta : 3 * 2 ^ (p.W - 1) * p.W ≤ 3 * budget := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  change ((3 * p.c + (3 * p.c + 1) + 1) * size + 3 * 2 ^ (p.W - 1) * p.W +
    (2 * size + 1) + 2) + (p.uBits + (p.W +
    (size * (2 * p.c * (p.r + 1) + 1) + p.W + size))) + 1 ≤ 24 * budget
  omega

/-- The paper's gate expansion algorithm as one uniform deterministic WordRAM program. -/
theorem gateExpansion_wordRAM :
    ∃ (registers C K : ℕ) (program : Cslib.WordRAM.Program .standard registers),
      0 < C ∧ 0 < K ∧ program.IsRandFree ∧
      ∀ (p : Grid), 1 ≤ p.b →
      ∀ (F : Bool → Bool → Bool) (left right : Fin p.c → Lane p),
        let input := gateExpansionInput p F left right
        let wordWidth := Cslib.WordRAM.logWidth K input.length
        Cslib.WordRAM.InputFits wordWidth input ∧
        Cslib.WordRAM.Fits wordWidth (input.length + C * 2 ^ p.W * (p.W + 1)) ∧
        let output := (gateExpansion p F left right).map gateMonomialMask
        ∀ width, wordWidth ≤ width →
        ∃ (state : Cslib.WordRAM.State registers) (steps address : ℕ),
          Cslib.WordRAM.Runs width program (.init input) state steps ∧
          Cslib.WordRAM.step width program state = .halt address ∧
          steps + 1 ≤ C * 2 ^ p.W * p.W ∧
          Cslib.WordRAM.Fits width (address + output.length) ∧
          state.data.mem address = output.length ∧
          ∀ i : Fin output.length, state.data.mem (address + 1 + i.val) = output.get i := by
  obtain ⟨registers, cap, pc, prog, _, frontier, _, hexec⟩ :=
    expansionDriverProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  let C := 24 * cap + 64
  obtain ⟨K, hK, hwidth⟩ := gateExpansionInput_fits C
  refine ⟨registers, C, K, stripRand prog, by dsimp [C]; omega, hK, isRandFree_stripRand prog, ?_⟩
  intro p hb F left right
  let input := gateExpansionInput p F left right
  let h := gridExpansionHeader p
  let s := Memory.State.init input
  let output := (gateExpansion p F left right).map gateMonomialMask
  let size : ℕ := 2 ^ p.W
  have hsize : 1 ≤ size := Nat.one_le_two_pow
  have hpos : 1 ≤ p.W := by
    have hh := (gridExpansionLimits p hb).2.2
    have hu := grid_uBits_pos p hb
    omega
  obtain ⟨hin, hfit⟩ := hwidth p hb F left right
  refine ⟨hin, hfit, ?_⟩
  intro outputWords width hw
  have hfit' : Fits width (input.length + 6 * size + 32) := by
    apply (hfit.mono hw).of_le
    change input.length + 6 * size + 32 ≤ input.length + C * size * (p.W + 1)
    have hC : 64 ≤ C := by dsimp [C]; omega
    have h₁ : 64 * size ≤ C * size := Nat.mul_le_mul_right _ hC
    have h₂ : C * size ≤ C * size * (p.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨hsafe, hspec⟩ := expansionDriverProg_spec p hb F left right width hfit'
  have hlen : 4 ≤ input.length := by
    dsimp only [input]
    rw [gateExpansionInput_length]
    omega
  have hheader (j : Fin 4) : input.getD j.val 0 = WordEncoding.encode h j := by
    fin_cases j <;> rfl
  obtain ⟨data, steps, hruns, hhalt, hmem, _, hsteps⟩ :=
    hexec width h input hheader hlen (hfit'.of_le (by omega)) (hin.mono hw) hsafe hspec.validHistory
  let address := (Memory.spec width).clientResult s (expansionDriverProg h)
  let finished := (Memory.spec width).clientState s (expansionDriverProg h)
  have hresult : ExpansionOutput width output address finished := hspec.post
  have hdatamem : data.mem = finished.mem := congrArg Memory.State.mem hmem
  refine ⟨⟨pc, data⟩, steps, address, runs_stripRand hruns, step_stripRand_of_halt hhalt, ?_,
    hresult.1, hdatamem ▸ hresult.2.1, hdatamem ▸ hresult.2.2⟩
  have hmc := (framedTriple_iff_realization.mp hspec).2.1
  have hbudget := expansionDriverBudget p hb
  have htotal :
      memoryCost (expansionDriverProg h) s + expansionDriverWork h + 1 ≤ 24 * (size * p.W) :=
    (Nat.add_le_add_right (Nat.add_le_add_right hmc _) _).trans hbudget
  have hposBudget : 1 ≤ size * p.W := hsize.trans (Nat.le_mul_of_pos_right _ hpos)
  calc
    _ ≤ cap * (memoryCost (expansionDriverProg h) s + expansionDriverWork h + 1) + 1 := hsteps
    _ ≤ cap * (24 * (size * p.W)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left _ htotal) _
    _ ≤ C * size * p.W := by
      rw [Nat.mul_assoc]
      have he : C * (size * p.W) = cap * (24 * (size * p.W)) + 64 * (size * p.W) := by dsimp [C]; ring
      rw [he]
      omega

end LevelledHE.Lib.GRead

end
