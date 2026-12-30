module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Tensor
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Integration by parts for a compactly supported scalar and a vector function
which is smooth near its support. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open MeasureTheory Set Filter QFTInfra.Foundation
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (Point 2)}

theorem integral_parts {φ : Point 2 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ O) (hO : IsOpen O) {f : Point 2 → E} (hf : ContDiffOn ℝ ∞ f O) (v : Point 2) :
    (∫ x, fderiv ℝ φ x v • f x) = -∫ x, φ x • fderiv ℝ f x v := by
  have hfd {x : Point 2} (hx : x ∈ O) : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
  have hdc : ContinuousOn (fun x => fderiv ℝ f x v) O :=
    ((hf.continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const)
  have hpc : Continuous fun x => fderiv ℝ φ x v :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₀ := fun x (hx : x ∉ tsupport φ) => image_eq_zero_of_notMem_tsupport hx
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (Point 2)))
    (v := v) (integrable_places hc hs hpc
      (fun x hx => by rw [fderiv_of_notMem_tsupport ℝ hx,zero_apply]) hf.continuousOn)
    (integrable_places hc hs hφ.continuous h₀ hdc) (integrable_places hc hs hφ.continuous h₀ hf.continuousOn)
    (fun x _ => (hφ.differentiable (by simp)) x) fun x hx => hfd (hs hx)
  rw [h,neg_neg]

/-- A function which is continuous on an open set and orthogonal to all tests
in this set vanishes there. -/
theorem zero_of_tests [CompleteSpace E] (hO : IsOpen O) {f : Point 2 → E} (hf : ContinuousOn f O)
    (h : ∀ φ : Point 2 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
      (∫ x, φ x • f x) = 0) {x : Point 2} (hx : x ∈ O) : f x = 0 := by
  have h₁ := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrableOn (μ := (volume : Measure (Point 2))) hO.measurableSet) h
  have h₂ : f =ᵐ[volume.restrict O] fun _ => 0 := (ae_restrict_iff' hO.measurableSet).mpr h₁
  exact Measure.eqOn_open_of_ae_eq h₂ hO hf continuousOn_const hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
