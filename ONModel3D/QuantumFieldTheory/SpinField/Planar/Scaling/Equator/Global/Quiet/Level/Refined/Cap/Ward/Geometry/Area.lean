module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Bridge.Area
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The stereographic area density is invariant under reflection in
a great circle, including circles with a finite pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere

open MeasureTheory Filter Real Set Metric
open EuclideanGeometry (inversion inversion_eq_center inversion_injective
  inversion_involutive hasFDerivAt_inversion)
open scoped Topology InnerProductSpace

variable {z w : ℂ} {R θ : ℝ}

def scale (z : ℂ) := 4 / (4+‖z‖^2)

def ratio (w z : ℂ) := (4+‖w‖^2) / ‖z-w‖^2

def size (w : ℂ) := sqrt (4+‖w‖^2)

def turn (w : ℂ) := inversion w (size w)

def mean (F : ℂ → ℝ) := ∫ z, scale z ^ 2 * F z

theorem size_pos (w : ℂ) : 0 < size w := sqrt_pos.mpr (by positivity)

theorem size_sq (w : ℂ) : size w ^ 2 = 4+‖w‖^2 := Real.sq_sqrt (by positivity)

theorem scale_pos (z : ℂ) : 0 < scale z := by unfold scale; positivity

theorem ratio_pos (h : z ≠ w) : 0 < ratio w z :=
  div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)))

theorem turn_eq (w z : ℂ) : turn w z = ratio w z • (z-w) + w := by
  rw [turn,inversion,dist_eq_norm,div_pow,size_sq,vsub_eq_sub,vadd_eq_add,ratio]

theorem radius (h : z ≠ w) :
    (4+‖turn w z‖^2) = ratio w z * (4+‖z‖^2) := by
  have he : 4 + ‖w‖^2 = ratio w z * ‖z-w‖^2 :=
    (div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne')).symm
  rw [turn_eq,norm_add_sq_real,norm_smul,Real.norm_of_nonneg (ratio_pos h).le,
    real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,mul_pow]
  have ha := norm_sub_sq_real z w
  linear_combination (1 - ratio w z) * he + ratio w z * ha

theorem invariant (h : z ≠ w) : ratio w z * scale (turn w z) = scale z := by
  rw [scale,scale,radius h]
  have := ratio_pos h
  field_simp

theorem turn_distance (w z : ℂ) :
    ‖turn w z - w‖^2 = ratio w z * (4+‖w‖^2) := by
  rw [turn_eq,add_sub_cancel_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  by_cases h : z = w
  · simp [ratio,h]
  rw [sq,mul_assoc,show ratio w z * ‖z-w‖^2 = 4+‖w‖^2 from
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_pos_iff.mpr (sub_ne_zero.mpr h)).ne')]

theorem jacobian (h : z ≠ w) :
    |(fderiv ℝ (turn w) z).det| = ratio w z ^ 2 := by
  rw [turn,(hasFDerivAt_inversion (R := size w) h).fderiv,dist_eq_norm]
  change |LinearMap.det (((size w / ‖z-w‖)^2) • ((ℝ ∙ (z-w))ᗮ.reflection.toLinearMap))| = _
  rw [LinearMap.det_smul,Complex.finrank_real_complex,Submodule.det_reflection,abs_mul,
    abs_pow,abs_pow,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_of_nonneg
      (div_nonneg (size_pos w).le (norm_nonneg _)),div_pow,size_sq]
  rfl

theorem transport (w : ℂ) (F : ℂ → ℝ) : mean F = mean (F ∘ turn w) := by
  have hd (z : ℂ) (hz : z ∈ ({w}ᶜ : Set ℂ)) :
      HasFDerivWithinAt (turn w) (fderiv ℝ (turn w) z) ({w}ᶜ : Set ℂ) z := by
    rw [turn]
    exact (hasFDerivAt_inversion (R := size w) (show z ≠ w from hz)).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  have he : turn w '' ({w}ᶜ : Set ℂ) = {w}ᶜ := by
    rw [turn]
    have hi (z : ℂ) (hz : z ≠ w) : inversion w (size w) z ≠ w :=
      fun h => hz ((inversion_eq_center (size_pos w).ne').mp h)
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun y hy => hi y hy))
      (fun y hy => ⟨_,hi y hy,inversion_involutive w (size_pos w).ne' y⟩)
  have hinj : Function.Injective (turn w) := by
    rw [turn]
    exact inversion_injective _ (size_pos w).ne'
  have hh := integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_singleton w).compl hd hinj.injOn (fun z => scale z^2 * F z)
  rw [he,restrict_compl_singleton] at hh
  refine hh.trans (integral_congr_ae ?_)
  filter_upwards [volume.ae_ne w] with z hz
  dsimp only [Function.comp_apply]
  rw [jacobian hz,smul_eq_mul,← mul_assoc,← mul_pow,invariant hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Sphere
end
