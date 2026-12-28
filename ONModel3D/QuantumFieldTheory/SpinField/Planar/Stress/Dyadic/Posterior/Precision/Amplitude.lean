module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Risk

/-! The amplitude derivatives on the two independent blocks of real channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

theorem cov_const_mul_left (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ)
    (X Y : Ω → ℝ) (a : ℝ) (p : Sample Ω K) :
    cov μ S (fun x => a * X x) Y p = a * cov μ S X Y p := by
  simp only [cov, mean, Pi.mul_apply, mul_assoc a, integral_const_mul]
  ring

theorem cov_const_mul_right (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ)
    (X Y : Ω → ℝ) (a : ℝ) (p : Sample Ω K) :
    cov μ S X (fun x => a * Y x) p = a * cov μ S X Y p := by
  simp only [cov, mean, Pi.mul_apply, mul_left_comm (X _) a, integral_const_mul]
  ring

theorem cross_const_mul (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ)
    (X Y : Ω → ℝ) (a b : ℝ) :
    cross μ S (fun x => a * X x) (fun x => b * Y x) = a ^ 2 * (b ^ 2 * cross μ S X Y) := by
  simp only [cross, cov_const_mul_left, cov_const_mul_right, mul_pow, integral_const_mul]
  rw [mul_left_comm]

theorem cross_observed (μ : ProbabilityMeasure Ω) (hs : ∀ i, Measurable (S i))
    (hx : Measurable X) (hy : Measurable Y) :
    cross μ S X Y =
      ∫ y, covariance (post μ S y) X Y ^ 2 ∂Heat.observed μ.toMeasure (signal S) 1 := by
  have hm {Z : Ω → ℝ} (hz : Measurable Z) :
      Measurable fun y => ∫ z, Z z ∂post μ S y :=
    measurable_post_mean μ hs measurable_id (F := fun _ => Z) (hz.comp measurable_snd)
  have hc : Measurable fun y => covariance (post μ S y) X Y :=
    (hm (hx.mul hy)).sub ((hm hx).mul (hm hy))
  exact (integral_map (Heat.measurable_read (measurable_signal hs) 1).aemeasurable
    ((hc.pow_const 2).aestronglyMeasurable (μ := Heat.observed μ.toMeasure (signal S) 1))).symm

theorem cov_zero (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ)
    (X : Ω → ℝ) (p : Sample Ω K) : cov μ S X 0 p = 0 := by
  simp [cov, mean]

variable {I J : Type} [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ}

def left (A : I → Ω → ℝ) (B : J → Ω → ℝ) (k r : ℝ) : I ⊕ J → Ω → ℝ :=
  Sum.elim (fun i x => r * A i x) (scale B k)

def right (A : I → Ω → ℝ) (B : J → Ω → ℝ) (h r : ℝ) : I ⊕ J → Ω → ℝ :=
  Sum.elim (scale A h) (fun j x => r * B j x)

variable [TopologicalSpace Ω]

omit [MeasurableSpace Ω] [Fintype I] [Fintype J] in
theorem line_left (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (k : ℝ) :
    Line (left A B k) (Sum.elim A (fun _ => 0)) where
  joint i := by
    cases i with
    | inl i => exact continuous_fst.mul ((hA i).comp continuous_snd)
    | inr j => exact continuous_const.mul ((hB j).comp continuous_snd)
  velocity i := by
    cases i with
    | inl i => exact hA i
    | inr j => exact continuous_const
  derivative t i ω := by
    cases i with
    | inl i => simpa [left] using (hasDerivAt_id' t).mul_const (A i ω)
    | inr j => exact hasDerivAt_const t (scale B k j ω)

omit [MeasurableSpace Ω] [Fintype I] [Fintype J] in
theorem line_right (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (h : ℝ) :
    Line (right A B h) (Sum.elim (fun _ => 0) B) where
  joint i := by
    cases i with
    | inl i => exact continuous_const.mul ((hA i).comp continuous_snd)
    | inr j => exact continuous_fst.mul ((hB j).comp continuous_snd)
  velocity i := by
    cases i with
    | inl i => exact continuous_const
    | inr j => exact hB j
  derivative t i ω := by
    cases i with
    | inl i => exact hasDerivAt_const t (scale A h i ω)
    | inr j => simpa [right] using (hasDerivAt_id' t).mul_const (B j ω)

variable [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem energy_left_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (k t : ℝ) :
    HasDerivAt (fun r => energy μ (left A B k r))
      (-(t * ∑ i, risk μ (left A B k t) (A i))) t := by
  have hd := (line_left hA hB k).energy_derivative μ t
  have he (i : I) : left A B k t (.inl i) = fun x => t * A i x := rfl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cov_zero, integral_zero,
    Finset.sum_const_zero, add_zero, he, cov_const_mul_left, integral_const_mul,
    ← Finset.mul_sum] at hd
  exact hd

theorem risk_right_derivative (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j)) (hX : Continuous X)
    (h t : ℝ) :
    HasDerivAt (fun r => risk μ (right A B h r) X)
      (-(2 * (t * ∑ j, cross μ (right A B h t) X (B j)))) t := by
  have hd := (line_right hA hB h).risk_derivative μ hX t
  have he (j : J) : right A B h t (.inr j) = fun x => t * B j x := rfl
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, cov_zero, mul_zero,
    integral_zero, Finset.sum_const_zero, zero_add, he, cov_const_mul_right,
    mul_assoc t, ← sq, integral_const_mul, ← Finset.mul_sum] at hd
  exact hd

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
