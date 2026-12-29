module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Measure
import Mathlib.Tactic.Linarith

/-! Longitudinal and transverse readings in a finite positive window.
No regularity of a field at a point is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical MeasureTheory Real
open Stress.Fixed.Construction

def transverse (Q : FieldLaw 2) (q f g : RealTest) : ℝ :=
  (∫ ω, ω (componentTest 1 f) * ω (componentTest 1 g) * exp (field q ω) ∂Q.toMeasure) /
    partition Q q

variable {Q : FieldLaw 2} {q f g : RealTest}

@[simp] theorem field_zero (ω : Field 2) : field 0 ω = 0 := by
  rw [field,componentTest,map_zero,map_zero]

@[simp] theorem partition_zero (Q : FieldLaw 2) : partition Q 0 = 1 := by
  simp [partition]

@[simp] theorem transverse_zero (Q : FieldLaw 2) (f g : RealTest) :
    transverse Q 0 f g = ∫ ω, ω (componentTest 1 f) * ω (componentTest 1 g) ∂Q.toMeasure := by
  simp [transverse]

theorem field_add (f g : RealTest) (ω : Field 2) : field (f+g) ω = field f ω + field g ω := by
  unfold field componentTest
  rw [map_add,map_add]

theorem field_smul (t : ℝ) (f : RealTest) (ω : Field 2) : field (t • f) ω = t * field f ω := by
  unfold field componentTest
  rw [map_smul,map_smul,smul_eq_mul]

theorem transverse_at_zero {Δ : ℝ} (hu : Stress.UnitCovariance Q Δ) (f g : RealTest) :
    transverse Q 0 f g = ∫ x, product Δ f g x := by
  rw [transverse_zero]
  have h := (hu 1 1 f g).2.2
  simp only [ite_true] at h
  exact h

theorem field_gaussian (hm : FirstZero.RegularLaw Q) (hq : Collision.Window q)
    {B : ℝ} (hb : 0 ≤ B) (hc : (Collision.moment Q [q] [q]).re ≤ B) (t : ℝ) :
    Integrable (fun ω => exp (t * field q ω)) Q.toMeasure ∧
      (∫ ω, exp (t * field q ω) ∂Q.toMeasure) ≤ max 2 B * exp (t^2 / Signal.rate B) := by
  have hk := Stress.Shear.Net.Law.controlled_window hm hq hb hc 0
  let a := Signal.rate B
  have ha : 0 < a := Signal.rate_pos B
  have he (ω : Field 2) : exp (t * field q ω) ≤ exp (a * (field q ω)^2) * exp (t^2/a) := by
    rw [← exp_add,exp_le_exp]
    apply (mul_le_mul_iff_right₀ ha).mp
    rw [mul_add a (a * _),mul_div_cancel₀ _ ha.ne']
    nlinarith only [sq_nonneg (a * field q ω - t),sq_nonneg (a * field q ω),sq_nonneg t]
  have hp := hk.integrable_exp.mul_const (exp (t^2/a))
  have hi : Integrable (fun ω => exp (t * field q ω)) Q.toMeasure := by
    refine hp.mono' ((continuous_field q).const_mul _).rexp.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_exp]
    exact he ω
  refine ⟨hi,(integral_mono hi hp he).trans ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hk.exp (exp_pos _).le

theorem partition_pos (hm : FirstZero.RegularLaw Q) (hq : Collision.Window q) :
    0 < partition Q q := by
  have he := field_gaussian hm hq (le_max_left 0 _) (le_max_right _ _)
  simpa only [one_mul,partition] using Sphere.partition_pos (fun t => (he t).1) 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
