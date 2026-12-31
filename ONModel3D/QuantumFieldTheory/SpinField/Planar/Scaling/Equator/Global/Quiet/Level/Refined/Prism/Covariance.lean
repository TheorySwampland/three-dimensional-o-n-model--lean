module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Prism.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For a time gap the reflected covariance costs at most the
squared mass times the power kernel at the gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open Collision.Mirror (point point_apply reflect reflect_apply)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open QFTInfra.Foundation (Point)
open Recovery.Plane (future)
open Recovery.Strong.Magnetic (info info_le)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R A L : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}
    {X : Lp ℝ 2 Q.toMeasure} {F : Point 2 → ℝ} {f : RealTest}

theorem inner_reading (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (f g : RealTest) : ⟪reading hu f,reading hu g⟫_ℝ =
      ∫ x : Point 2 × Point 2, Collision.powerKernel Δ x.1 x.2 * f x.1 * g x.2 := by
  have hi := hu 0 0 f g
  simp only [ite_true] at hi
  refine Eq.trans ?_ hi.2.2
  have h := hi.2.1.aestronglyMeasurable
  rw [Level.Even.inner_eq]
  rw [ProbabilityMeasure.toMeasure_map] at h ⊢
  erw [integral_map (Sphere.scale_law Q c).measurable.aemeasurable h]
  exact integral_congr_ae ((reading_ae hu f).mul (reading_ae hu g))

theorem covariance (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : 0 < Δ) (hR : 0 < R) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≠ 0 → R/2 ≤ x 0) :
    Quarter.reflection (reading hu f) ≤ R^(-2*Δ)*(∫ x, f x)^2 := by
  let g := reflect 0 f
  have hi := hu 0 0 f g
  simp only [ite_true] at hi
  have hj := ((f.integrable (μ := volume)).mul_prod (g.integrable (μ := volume))).const_mul
    (R^(-2*Δ))
  have he : (∫ x : Point 2 × Point 2, R^(-2*Δ) * (f x.1 * g x.2)) =
      R^(-2*Δ)*(∫ x, f x)^2 := by
    rw [integral_const_mul,Measure.volume_eq_prod,integral_prod_mul f g,
      show (∫ x, g x) = ∫ x, f x from reflect_mass f,sq]
  rw [reflected hr,reflect_reading,inner_reading,← he]
  refine integral_mono hi.1 hj ?_
  intro x
  change radius (x.1-x.2)^(-2*Δ)*f x.1*g x.2 ≤ R^(-2*Δ)*(f x.1*g x.2)
  by_cases h₁ : f x.1 = 0
  · rw [h₁,mul_zero,zero_mul,mul_zero]
  by_cases h₂ : g x.2 = 0
  · rw [h₂,mul_zero,mul_zero,mul_zero]
  have h₃ := h (point 0 x.2) h₂
  rw [point_apply,ite_eq_left rfl] at h₃
  have h₄ := (norm_le_pi_norm (x.1-x.2) 0).trans (Collision.norm_le_radius _)
  rw [Pi.sub_apply,Real.norm_eq_abs] at h₄
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hR ?_ (by linarith only [hΔ]))
    (mul_nonneg (hf _) (hf (point 0 x.2)))
  exact le_trans (by linarith only [h₃,h x.1 h₁]) ((le_abs_self _).trans h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Prism
