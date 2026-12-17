module

public import LevelledHE.Defs.SE.Assumptions
public import CslibFrontier.Probability.PMF.UniformImage
public import CslibFrontier.Probability.Uniform

@[expose] public section

namespace LevelledHE.Lib.SEParams

open SE Cslib.Probability

/-- The exact law on a nonempty natural range is uniform on the value representatives. -/
theorem uniformRange_of_zmod (m : ℕ) [NeZero m] :
    uniformRange m = (PMF.uniformOfFintype (ZMod m)).map ZMod.val := by
  classical
  have hm := NeZero.pos m
  have hr : (Finset.range m).Nonempty := ⟨0, Finset.mem_range.mpr hm⟩
  have himage : Finset.univ.image (ZMod.val : ZMod m → ℕ) = Finset.range m := by
    ext a
    constructor
    · intro ha
      obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
      exact Finset.mem_range.mpr (ZMod.val_lt z)
    · intro ha
      exact Finset.mem_image.mpr ⟨(a : ZMod m), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp ha)⟩
  have hi : Function.Injective (ZMod.val : ZMod m → ℕ) := by
    intro a b h
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : ZMod m)) h
  unfold uniformRange PMF.uniformOfFintype
  rw [dite_eq_left hr, PMF.map_uniformOfFinset_of_injOn _ _ hi.injOn]
  ext a
  simp only [PMF.uniformOfFinset_apply, himage]

/-- Addition modulo the range size preserves exact uniform draws. -/
theorem uniformRange_map_translate (m k : ℕ) (hm : m ≠ 0) :
    (uniformRange m).map (fun a => (a + k) % m) = uniformRange m := by
  let _ : NeZero m := ⟨hm⟩
  rw [uniformRange_of_zmod, PMF.map_comp]
  conv_rhs => rw [← PMF.uniformOfFintype_map_add_right (k : ZMod m), PMF.map_comp]
  congr 1
  funext z
  change (z.val + k) % m = (z + (k : ZMod m)).val
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val]

end LevelledHE.Lib.SEParams

end
