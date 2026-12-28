module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Tangent
public import Mathlib.Topology.Algebra.Module.Determinant

/-! The absolute Jacobian combines the inverse cube of the conformal
denominator with the rank-one clock determinant. The latter is positive
uniformly across the shell at large separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}

def weight (ρ t : ℝ) (x : Point 2) :=
  ratio (fderiv ℝ base x) (velocity ρ x) t

theorem det_frame (h : 0 < scale ρ t x) : |det (frame ρ t x)| = 1 := by
  have he := congrArg Matrix.det (frame_orthogonal h)
  rw [det_mul,det_transpose,det_one] at he
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rwa [sq_abs,one_pow,sq]

theorem jacobian (h : 0 < scale ρ t x) (hw : 0 ≤ weight ρ t x) :
    |(fderiv ℝ (chart ρ t) x).det| = (scale ρ t x)⁻¹ ^ 3 * weight ρ t x := by
  rw [ContinuousLinearMap.det,← LinearMap.det_toMatrix',matrix h,det_smul,det_mul,
    det_update,abs_mul,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr h) _),det_frame h,
    one_mul,Fintype.card_fin]
  rw [← weight,abs_of_nonneg hw]

theorem weight_eventually :
    ∀ᶠ ρ : ℝ in atTop, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ region (Point 2),
      0 < weight ρ t x := by
  obtain ⟨A,hA,ha⟩ := gradient (Point 2)
  obtain ⟨D,hD,hd⟩ := speed
  filter_upwards [eventually_gt_atTop (A*D)] with ρ hρ t ht x hx
  have h₀ := (mul_pos hA hD).trans hρ
  have hb : ‖fderiv ℝ base x‖ ≤ A := by rw [base_eq]; exact ha _ _
  have hv := eval_le hb (velocity_le (hd _ hx) h₀)
  have he : |t*fderiv ℝ base x (velocity ρ x)| < 1 := by
    rw [abs_mul,abs_of_nonneg ht.1]
    refine lt_of_le_of_lt ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hv) ?_
    rw [← mul_div_assoc,div_lt_one h₀]
    exact hρ
  unfold weight ratio
  linarith only [(abs_lt.mp he).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
