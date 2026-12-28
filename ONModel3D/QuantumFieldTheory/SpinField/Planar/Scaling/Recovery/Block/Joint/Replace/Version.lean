module

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Quadratic

/-! Use versions bounded at every point before multiplying recordings
from different regions. Conditional averaging can move across the
pairing of two bounded variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace

open MeasureTheory Filter

variable {Ω : Type} {A U : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}

def version (μ : Measure Ω) (A : MeasurableSpace Ω) (f : Ω → ℝ) (x : Ω) :=
  letI := m
  max 0 (min 1 ((μ[f | A]) x))

omit [IsProbabilityMeasure μ] in
theorem measurable_version : Measurable[A] (version μ A f) :=
  measurable_const.max (measurable_const.min stronglyMeasurable_condExp.measurable)

omit [IsProbabilityMeasure μ] in
theorem version_mem (x : Ω) : version μ A f x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem integrable (hf : Measurable f) (hF : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (hF x).1).trans_le (hF x).2)

theorem version_ae (ha : A ≤ m) (hf : Measurable f) (hF : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    version μ A f =ᵐ[μ] μ[f | A] := by
  have hp := condExp_nonneg (m := A) (μ := μ) (f := f)
    (.of_forall fun x => (hF x).1)
  have hq := condExp_mono (m := A) (μ := μ) (integrable hf hF) (integrable_const (1:ℝ))
    (.of_forall fun x => (hF x).2)
  rw [condExp_const ha] at hq
  filter_upwards [hp,hq] with x hx hy
  exact (congrArg (max 0) (min_eq_right hy)).trans (max_eq_right hx)

theorem average (ha : A ≤ m) (hf : Measurable f) (hF : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : Measurable[A] g) (hG : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, f x * g x ∂μ) = ∫ x, version μ A f x * g x ∂μ := by
  have hi := integrable (μ := μ) hf hF
  have hj := hi.mul_bdd (hg.mono ha le_rfl).aestronglyMeasurable
    (.of_forall fun x => (Real.norm_of_nonneg (hG x).1).trans_le (hG x).2)
  have ht := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable hj hi
  exact (integral_condExp (μ := μ) (f := f * g) ha).symm.trans
    (integral_congr_ae (ht.trans ((version_ae ha hf hF).symm.mul (EventuallyEq.refl _ g))))

theorem exchange (ha : A ≤ m) (hf : Measurable f) (hF : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (hg : Measurable g) (hG : ∀ x, g x ∈ Set.Icc (0:ℝ) 1) :
    (∫ x, g x * version μ A f x ∂μ) = ∫ x, version μ A g x * f x ∂μ := by
  rw [average ha hg hG measurable_version version_mem]
  simp_rw [mul_comm (version μ A g _)]
  exact (average ha hf hF measurable_version version_mem).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint.Replace
end
