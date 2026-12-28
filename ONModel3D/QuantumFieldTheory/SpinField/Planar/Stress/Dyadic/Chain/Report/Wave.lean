module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Moment
public import ONModel3D.StatisticalMechanics.Cylinder.Characteristic.Gaussian
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A geometric error bound for the Fourier polynomial

Doubling the argument of the real exponential pays for all Taylor
orders at once. This form can be averaged under the uniform square
exponential bound for a single sensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.Cylinder.Characteristic (wave)

private theorem exp_geometric (n : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y - (∑ j ∈ Finset.range n, y ^ j / j.factorial) ≤
      Real.exp (2 * y) / 2 ^ n := by
  have ht : Tendsto (fun m => ∑ j ∈ Finset.range m, y ^ j / j.factorial) atTop
      (𝓝 (Real.exp y)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (NormedSpace.expSeries_div_summable y).hasSum.tendsto_sum_nat
  refine le_of_tendsto (ht.sub_const _) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [← Finset.sum_Ico_eq_sub _ hm, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n),
    Finset.sum_mul]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 2 * y) m)
  calc
    _ ≤ ∑ j ∈ Finset.Ico n m, (2 * y) ^ j / j.factorial := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [mul_pow, mul_comm (_ / _), mul_div_assoc]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Finset.mem_Ico.mp hj).1) (by positivity)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
      (fun _ _ _ => by positivity)

def polynomial (n : ℕ) (s : ℝ) : ℂ :=
  ∑ m ∈ Finset.range n, ((s : ℂ) * Complex.I) ^ m / m.factorial

theorem wave_geometric (n : ℕ) (s : ℝ) :
    ‖wave s - polynomial n s‖ ≤ Real.exp (2 * |s|) / 2 ^ n := by
  refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact exp_geometric n (abs_nonneg s)

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
