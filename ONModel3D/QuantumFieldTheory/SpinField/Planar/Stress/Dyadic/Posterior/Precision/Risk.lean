module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Expectation

/-! The posterior variance is the prior second moment minus the prediction gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]

theorem integral_mean (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hX : Continuous X) :
    (∫ p, mean μ S X p ∂μ.toMeasure.prod (Heat.noise K)) = ∫ x, X x ∂μ.toMeasure := by
  have hi : Integrable X μ.toMeasure := hX.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs := fun i => (hS i).measurable
  have h := exchange (μ := μ) hs (F := fun p => X p.1)
    (hX.measurable.comp measurable_fst) (hi.comp_fst (Heat.noise K))
  rw [integral_fun_fst X, probReal_univ, one_smul] at h
  exact h.symm

theorem value_eq_sq (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hX : Continuous X) :
    value μ S X = ∫ p, mean μ S X p ^ 2 ∂μ.toMeasure.prod (Heat.noise K) := by
  have hs := fun i => (hS i).measurable
  let m (y : K → ℝ) := ∫ x, X x ∂post μ S y
  have hm : Measurable m :=
    measurable_post_mean μ hs measurable_id (F := fun _ => X) (hX.measurable.comp measurable_snd)
  have hf : Measurable (fun p : Sample Ω K => 2 * X p.1 * m p.2 - m p.2 ^ 2) :=
    ((measurable_const.mul (hX.measurable.comp measurable_fst)).mul
      (hm.comp measurable_snd)).sub ((hm.comp measurable_snd).pow_const 2)
  refine (exchange hs hf (integrable_gain μ hS hX)).trans (integral_congr_ae (.of_forall fun p => ?_))
  let y := report S p
  have hp := post_probability μ hs y
  have hi : Integrable X (post μ S y) :=
    hX.integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ x, 2 * X x * m y - m y ^ 2 ∂post μ S y) = m y ^ 2
  rw [integral_sub ((hi.const_mul _).mul_const _) (integrable_const _),
    integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  dsimp only [m]
  ring

theorem integrable_mean (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i))
    (hX : Continuous X) :
    Integrable (mean μ S X) (μ.toMeasure.prod (Heat.noise K)) := by
  obtain ⟨D, hd⟩ := compact_bound hX
  have hs := fun i => (hS i).measurable
  refine Integrable.of_bound (measurable_mean μ hs hX.measurable).aestronglyMeasurable D
    (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  exact (Real.norm_eq_abs _).trans_le (abs_mean (post μ S (report S p)) hd)

theorem risk_eq (μ : ProbabilityMeasure Ω) (hS : ∀ i, Continuous (S i)) (hX : Continuous X) :
    risk μ S X = (∫ x, X x ^ 2 ∂μ.toMeasure) - value μ S X := by
  have hu := integrable_mean μ hS (X := X * X) (hX.mul hX)
  have hm := integrable_cov μ hS hX hX
  have hi : Integrable (fun p => mean μ S X p ^ 2) (μ.toMeasure.prod (Heat.noise K)) := by
    have hv : Integrable (fun p => mean μ S (X * X) p - cov μ S X X p)
        (μ.toMeasure.prod (Heat.noise K)) := hu.sub hm
    simpa only [cov, sub_sub_cancel, sq] using hv
  rw [value_eq_sq μ hS hX]
  have he (x) : X x ^ 2 = (X * X) x := sq _
  simp_rw [he]
  rw [← integral_mean μ hS (hX.mul hX), ← integral_sub hu hi]
  simp only [risk, cov, sq]

theorem Line.risk_derivative {A : ℝ → K → Ω → ℝ} (h : Line A V)
    (μ : ProbabilityMeasure Ω) (hX : Continuous X) (t : ℝ) :
    HasDerivAt (fun r => risk μ (A r) X)
      (-(2 * ∑ i, ∫ p, cov μ (A t) X (A t i) p * cov μ (A t) X (V i) p
        ∂μ.toMeasure.prod (Heat.noise K))) t := by
  simp_rw [fun r => risk_eq μ (h.at_time r) hX]
  exact (h.value_derivative μ hX t).const_sub _

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
