module

public import ONModel3D.StatisticalMechanics.Susceptibility.Window.Translate
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Lift
public import ONModel3D.StatisticalMechanics.Susceptibility.Scale.Definition

/-! Passing from a marked vertex to an endpoint of its marked edge changes
each coordinate by at most one. The enlarged time strip and the offset in
the truncated radial weight absorb both endpoint changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window

open PhaseDiagram.Threshold

variable {L : Side} {n : ℕ} {H : Finset (Cube L)} {x y z u : Cube L}

theorem weight_shift {r s : ℕ} (hrs : r ≤ s+2) (n : ℕ) :
    weight n r ≤ 2 * min 1 ((1 + (s : ℝ)) / n) := by
  rcases le_total (1 : ℝ) ((1 + (s : ℝ)) / n) with hs | hs
  · rw [min_eq_left hs]
    exact (weight_le_one _ _).trans (by norm_num)
  rw [min_eq_right hs, ← mul_div_assoc]
  have ht : (r : ℝ) ≤ 2 * (1 + (s : ℝ)) := by
    exact_mod_cast (by omega : r ≤ 2 * (1+s))
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_right ht (Nat.cast_nonneg _))

theorem radius_shift (hz : radius (z-x) ≤ 1) (hu : radius (u-y) ≤ 1) :
    radius (y-x) ≤ radius (u-z) + 2 := by
  have h₁ := radius_triangle y u x
  have h₂ := radius_triangle u z x
  rw [radius_sub_comm y u] at h₁
  omega

theorem strip_shift (hn : 0 < n) (hy : y ∈ strip H n x)
    (hz : radius (z-x) ≤ 1) (hu : radius (u-y) ≤ 1) :
    level (u 2 - z 2) ≤ 16*n := by
  have h₁ := level_triangle (u 2) (y 2) (z 2)
  have h₂ := level_triangle (y 2) (x 2) (z 2)
  have h₃ := coord_le hz 2
  have h₄ := coord_le hu 2
  have h₅ := (Finset.mem_filter.mp hy).2
  rw [level_sub_comm (x 2) (z 2)] at h₂
  omega

theorem enlarge (hn : 0 < n) (hy : y ∈ strip H n x)
    (hz : radius (z-x) ≤ 1) (hu : radius (u-y) ≤ 1) :
    (weight n (radius (y-x)))^2 ≤ 4 * Scale.weight n (Kernel.lift (u-z)) := by
  have ht := strip_shift hn hy hz hu
  change (weight n (radius (y-x)))^2 ≤ 4 * (if level (u 2 - z 2) ≤ 16*n then
    (min 1 ((1 + (radius (u-z) : ℝ)) / n))^2 else 0)
  rw [ite_eq_left ht]
  apply (pow_le_pow_left₀ (weight_nonneg _ _) (weight_shift (radius_shift hz hu) n) 2).trans
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Window
end
