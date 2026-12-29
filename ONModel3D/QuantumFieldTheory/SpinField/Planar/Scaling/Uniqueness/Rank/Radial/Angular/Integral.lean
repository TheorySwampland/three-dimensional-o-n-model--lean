module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A strongly measurable operator family can be averaged one vector
at a time under a common integrable bound on the operator norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open MeasureTheory

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [MeasurableSpace X]

structure Average (μ : Measure X) (A : X → H →L[ℝ] H) (g : X → ℝ) : Prop where
  integrable : Integrable g μ
  bound : ∀ᵐ x ∂μ, ‖A x‖ ≤ g x
  measurable : ∀ v, AEStronglyMeasurable (fun x => A x v) μ

namespace Average

variable {μ : Measure X} {A : X → H →L[ℝ] H} {g : X → ℝ}

private theorem apply_bound (h : Average μ A g) (v : H) :
    ∀ᵐ x ∂μ, ‖A x v‖ ≤ g x * ‖v‖ := by
  filter_upwards [h.bound] with x hx
  exact ((A x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem apply_integrable (h : Average μ A g) (v : H) :
    Integrable (fun x => A x v) μ :=
  (h.integrable.mul_const ‖v‖).mono' (h.measurable v) (h.apply_bound v)

theorem integral_bound (h : Average μ A g) (v : H) :
    ‖∫ x, A x v ∂μ‖ ≤ (∫ x, g x ∂μ) * ‖v‖ := by
  rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.integrable.mul_const _) (h.apply_bound v)

def map (h : Average μ A g) : H →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ x, A x v ∂μ
      map_add' := fun v w => by
        simp only [map_add]
        exact integral_add (h.apply_integrable v) (h.apply_integrable w)
      map_smul' := fun c v => by
        simp only [map_smul,RingHom.id_apply]
        exact integral_smul c (fun x => A x v) }
    (∫ x, g x ∂μ) h.integral_bound

theorem map_apply (h : Average μ A g) (v : H) : h.map v = ∫ x, A x v ∂μ := rfl

theorem map_bound (h : Average μ A g) : ‖h.map‖ ≤ ∫ x, g x ∂μ :=
  h.map.opNorm_le_bound (integral_nonneg_of_ae (h.bound.mono fun x hx =>
    (A x).opNorm_nonneg.trans hx)) h.integral_bound

end Average

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
