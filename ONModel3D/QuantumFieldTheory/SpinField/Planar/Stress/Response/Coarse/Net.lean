module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Smoothing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Build

/-! The uniform second moment bound for an actual oriented Gaussian net
with a fixed relative spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Grid


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A : ℝ} {k : ℕ}

theorem depth_large (hA : 0 ≤ A) : ∀ᶠ h in 𝓝[>] (0 : ℝ), 1 ≤ depth A h := by
  filter_upwards [log_tends.eventually_ge_atTop 0] with h hh
  exact Real.one_le_rpow (le_add_of_nonneg_right hh) hA

theorem net_moment (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (H : Marks)
    (hk : 4 ≤ (k : ℝ)) (hA : 0 ≤ A) : Moment ν (Net.reading W ν H k) A := by
  refine ⟨Net.bound W k, 24, Net.bound_pos W hk, ?_⟩
  filter_upwards [positive, depth_large hA] with h hp hM
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * h) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hp
  filter_upwards [eventually_gt_atTop 0, ht.eventually_ge_atTop 4] with n hn hℓ i j
  have hl := (Net.valid_plan W H hν hk hℓ hM).local_bound hν (Signal.rate_pos _)
    ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)) hM
    (by positivity : 0 < (k : ℝ) ^ 3) (by positivity : 0 < (n:ℝ)*h)
  obtain ⟨hi, he⟩ := hl.state i j
  refine ⟨hi.const_mul ((n : ℝ) ^ 3), ?_⟩
  simp only [Mesh.physical, Matrix.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq ?_
  change (n:ℝ)^3 * (Net.bound W k * ((n:ℝ)*h)⁻¹ ^ 3 * depth A h ^ 24) = _
  rw [show (24 : ℝ) = ((24 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Coarse
end
