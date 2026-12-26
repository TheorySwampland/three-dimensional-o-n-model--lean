module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Error
public import Mathlib.Analysis.Normed.Group.Tannery

/-! The dimensions of the polarization spaces give a summable
majorant that is independent of both the kernel and the translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open Filter Restriction
open scoped Topology

variable {r : ℕ}

def weighted (N : ℕ+) (r n : ℕ) (a : Occupation) :=
  error N n a * Real.exp (-(r : ℝ) * frequency a)

def majorant (N : ℕ+) (r : ℕ) (a : Occupation) :=
  2 * ((Module.finrank ℂ (polarization N a) : ℝ) * Real.exp (-(r : ℝ) * frequency a))

theorem weighted_le (N : ℕ+) (r n : ℕ) (a : Occupation) :
    ‖weighted N r n a‖ ≤ majorant N r a := by
  rw [weighted, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (error_nonneg _ _ _) (Real.exp_pos _).le), majorant, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (error_bound N n a) (Real.exp_pos _).le

theorem summable_majorant (N : ℕ+) (hr : 0 < r) : Summable (majorant N r) :=
  (Fock.dimension_sum N hr).summable.mul_left 2

theorem summable_weighted (N : ℕ+) (hr : 0 < r) (n : ℕ) : Summable (weighted N r n) :=
  (summable_majorant N hr).of_norm_bounded (weighted_le N r n)

theorem sum_zero (N : ℕ+) (hr : 0 < r) :
    Tendsto (fun n => ∑' a, weighted N r n a) atTop (𝓝 0) := by
  have h (a : Occupation) : Tendsto (fun n => weighted N r n a) atTop (𝓝 0) := by
    simpa only [weighted, zero_mul] using
      (error_zero N a).mul_const (Real.exp (-(r : ℝ) * frequency a))
  simpa only [tsum_zero] using
    tendsto_tsum_of_dominated_convergence (f := weighted N r) (g := fun _ => 0)
      (summable_majorant N hr) h (Eventually.of_forall (weighted_le N r))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
