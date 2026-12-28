module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Factor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Volume factor for a diamond translation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open MeasureTheory Set

variable {x : Point 2} (s : ℝ)

private def pole (s : ℝ) := (flowParameter s)⁻¹ • time
private def scale (s : ℝ) := -(1 - flowParameter s ^ 2) / flowParameter s ^ 2

private theorem square_pole (hq : flowParameter s ≠ 0) (x : Point 2) :
    minkowski (x + pole s) (x + pole s) = flowDenom s x / flowParameter s ^ 2 := by
  simp [minkowski, pole, time, flowDenom]
  field_simp
  ring

private theorem scaled_pole (hq : flowParameter s ≠ 0) (hx : x ∈ region) :
    scale s * (-minkowski (x + pole s) (x + pole s))⁻¹ = flowFactor s x := by
  have hd := denom_pos s hx
  rw [square_pole s hq, scale, flowFactor]
  field_simp

private theorem moved_pole (hq : flowParameter s ≠ 0) (hx : x ∈ region) :
    flowPoint s x = pole s + scale s • point false (x + pole s) := by
  have hd := denom_pos s hx
  rw [point, smul_smul, scaled_pole s hq hx]
  funext i
  cases i using Fin.cases with
  | zero =>
    change flowPoint s x 0 = pole s 0 + flowFactor s x * Critical.Reconstruction.timeMirror (x + pole s) 0
    rw [time_coordinate]
    simp [pole, Critical.Reconstruction.timeMirror_apply,
      QFTInfra.OsterwalderSchraderAxiom.timeReflection]
    rw [flowFactor, flowOffset]
    generalize he : flowDenom s x = d at hd ⊢
    field_simp
    rw [← he, flowDenom]
    ring
  | succ i =>
    have ht : time i.succ = 0 := by fin_cases i <;> rfl
    simp [flowPoint, pole, turn, Critical.Reconstruction.timeMirror_apply,
      QFTInfra.OsterwalderSchraderAxiom.timeReflection, ht]

theorem differentiable_at (hx : x ∈ region) : DifferentiableAt ℝ (flowPoint s) x :=
  ((ConformalFieldTheory.Ward.point_smooth (p := (s, x)) (denom_pos s hx).ne').differentiableAt
    (by simp)).comp x (differentiableAt_const s |>.prodMk differentiableAt_id)

theorem volume_factor (hx : x ∈ region) :
    |(fderiv ℝ (flowPoint s) x).det| = flowFactor s x ^ 3 := by
  by_cases hq : flowParameter s = 0
  · have he : flowPoint s = id := by
      funext y
      simp [flowPoint, flowFactor, flowOffset, flowDenom, hq]
    rw [he, fderiv_id]
    change |LinearMap.det (LinearMap.id : Point 2 →ₗ[ℝ] Point 2)| = _
    simp [flowFactor, flowDenom, hq]
  have hm : minkowski (x + pole s) (x + pole s) ≠ 0 := by
    rw [square_pole s hq]
    exact ((div_pos (denom_pos s hx) (sq_pos_of_ne_zero hq))).ne'
  have hd := ((Inversion.differentiable false hm).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const (pole s))).const_smul (scale s)
  have he := (hd.const_add (pole s)).congr_of_eventuallyEq
    (f₁ := flowPoint s) ((region_open.eventually_mem hx).mono fun y hy => moved_pole s hq hy)
  rw [he.fderiv]
  change |LinearMap.det (scale s • (fderiv ℝ (point false) (x + pole s)).toLinearMap)| = _
  rw [LinearMap.det_smul, show Module.finrank ℝ (Point 2) = 3 by simp [Point], abs_mul, abs_pow]
  change |scale s| ^ 3 * |(fderiv ℝ (point false) (x + pole s)).det| = _
  rw [Inversion.jacobian false hm, ← mul_pow, ← abs_neg (minkowski _ _), ← abs_inv,
    ← abs_mul, scaled_pole s hq hx, abs_of_pos (factor_pos s hx)]

theorem substitute {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Point 2 → E) :
    (∫ x in region, A x) = ∫ x in region, (flowFactor s x ^ 3) • A (flowPoint s x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hi : InjOn (flowPoint s) region := by
    intro u hu v hv h
    rw [← inverse s hu, h, inverse s hv]
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume region_open.measurableSet
    (f' := fderiv ℝ (flowPoint s)) (fun _ hx => (differentiable_at s hx).hasFDerivAt.hasFDerivWithinAt)
    hi A
  rw [image] at he
  refine he.trans (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem region_open.measurableSet] with x hx
  rw [volume_factor s hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
