module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Integral
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! A real weight may change sign. Its uniform absolute bound,
together with a common integrable price, bounds the weighted integral
independently of the vector being tested. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology

variable {H X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {S : Set X}

theorem average_weighted (A : X → H →L[ℝ] H) (f g : X → ℝ) {M : ℝ}
    (hs : MeasurableSet S) (hi : IntegrableOn g S μ)
    (hb : ∀ x ∈ S, ‖A x‖ ≤ g x) (hf : ContinuousOn f S) (hm : ∀ x ∈ S, |f x| ≤ M)
    (hc : ∀ v, ContinuousOn (fun x => A x v) S) :
    Average (μ.restrict S) (fun x => f x • A x) (fun x => M * g x) := by
  refine ⟨hi.const_mul M,?_,fun v => ?_⟩
  · filter_upwards [ae_restrict_mem hs] with x hx
    have hM := (abs_nonneg _).trans (hm x hx)
    have hg := (A x).opNorm_nonneg.trans (hb x hx)
    refine (f x • A x).opNorm_le_bound (mul_nonneg hM hg) fun v => ?_
    rw [smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (hm x hx) ((A x).le_of_opNorm_le (hb x hx) v) (norm_nonneg _) hM
  simp only [smul_apply]
  exact (hf.smul (hc v)).aestronglyMeasurable hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
