module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.FieldIntegral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Radial
public import Mathlib.Analysis.Calculus.Deriv.Mul
import ONModel3D.StatisticalMechanics.PhaseDiagram.Laplace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The first two moments of one spin which is attached to a unit vector. The second
moment is an affine function of the square of the coordinate, moderate.md, section 6,
item 5. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory PhaseDiagram PhaseDiagram.Threshold Filter
open scoped InnerProductSpace Topology

theorem part_deriv {n : ℕ} (hn : 0 < n) : HasDerivAt (part n) (part (n + 2) 1 / (2 * n)) 1 := by
  let M : ℕ+ := ⟨n, hn⟩
  let e : SpinSpace M := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hc : Continuous fun s : Spin M => ⟪s.val, e⟫_ℝ :=
    continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const
  have h1 (r : ℝ) : ∫ s : Spin M, Real.exp (r * ⟪s.val, e⟫_ℝ) ∂sphereLaw M = part n (r ^ 2) := by
    have h := integral_partition (N := M) (r • e)
    simp only [inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs] at h
    exact h
  have h2 := Laplace.hasDerivAt_integral (sphereLaw M) ⟨fun _ => 1, continuous_const⟩ ⟨_, hc⟩ 1
  simp only [ContinuousMap.coe_mk, one_mul, h1] at h2
  have h3 := integral_field (N := M) e e
  rw [real_inner_self_eq_norm_sq, he] at h3
  rw [h3] at h2
  have h4 := HasDerivAt.comp_of_eq (1 : ℝ) h2 (Real.hasDerivAt_sqrt one_ne_zero) Real.sqrt_one.symm
  refine (h4.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_gt_nhds (zero_lt_one' ℝ)] with x hx
    simp only [Function.comp_apply, Real.sq_sqrt hx.le]
  · rw [Real.sqrt_one]
    change 1 ^ 2 * part (n + 2) (1 ^ 2) / n * (1 / (2 * 1)) = _
    rw [one_pow]
    ring

variable {N : ℕ+}

theorem integral_inner_sq {u v : SpinSpace N} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∫ s : Spin N, ⟪s.val, v⟫_ℝ ^ 2 * Real.exp ⟪s.val, u⟫_ℝ ∂sphereLaw N =
      (part (N.val + 2) 1 + ⟪u, v⟫_ℝ ^ 2 * (part (N.val + 4) 1 / (N.val + 2))) / N.val := by
  have hc (w : SpinSpace N) : Continuous fun s : Spin N => ⟪s.val, w⟫_ℝ :=
    continuous_subtypeVal.inner (𝕜 := ℝ) continuous_const
  let c := ⟪u, v⟫_ℝ
  have h1 (t : ℝ) : ∫ s : Spin N, ⟪s.val, v⟫_ℝ * Real.exp ⟪s.val, u⟫_ℝ *
      Real.exp (t * ⟪s.val, v⟫_ℝ) ∂sphereLaw N =
        (c + t) * part (N.val + 2) (1 + 2 * c * t + t ^ 2) / N.val := by
    have h := integral_field (u + t • v) v
    have hn : ‖u + t • v‖ ^ 2 = 1 + 2 * c * t + t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, hu, hv, mul_one, Real.norm_eq_abs, sq_abs]
      simp only [c]
      ring
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, hn, one_pow,
      mul_one] at h
    rw [← h]
    refine integral_congr_ae (.of_forall fun s => ?_)
    simp only [inner_add_right, inner_smul_right, Real.exp_add, mul_assoc]
  have h2 := Laplace.hasDerivAt_integral (sphereLaw N)
    ⟨fun s => ⟪s.val, v⟫_ℝ * Real.exp ⟪s.val, u⟫_ℝ, (hc v).mul (hc u).rexp⟩ ⟨_, hc v⟩ 0
  simp only [ContinuousMap.coe_mk, h1, zero_mul, Real.exp_zero, mul_one] at h2
  have hd : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id 0
  have h3 : HasDerivAt (fun t : ℝ => 1 + 2 * c * t + t ^ 2) (2 * c) 0 := by
    have h4 : HasDerivAt (fun t : ℝ => 1 + 2 * c * t) (2 * c) 0 := by
      simpa using (hd.const_mul (2 * c)).const_add 1
    simpa using h4.fun_add (hd.fun_pow 2)
  have h5 := HasDerivAt.comp_of_eq (0 : ℝ) (part_deriv (n := N.val + 2) (by omega)) h3 (by simp)
  have h6 := ((hd.const_add c).fun_mul h5).div_const (N.val : ℝ)
  have h7 := h2.unique h6
  simp only [Function.comp_def, mul_zero, add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at h7
  refine Eq.trans (integral_congr_ae (.of_forall fun s => ?_)) (h7.trans ?_)
  · simp only
    ring
  · push_cast
    simp only [c]
    field_simp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
