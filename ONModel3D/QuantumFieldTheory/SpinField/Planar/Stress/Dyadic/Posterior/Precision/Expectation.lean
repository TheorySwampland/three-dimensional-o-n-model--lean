module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Integrable

/-! Differentiation of expected log density and expected quadratic gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

def energy (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) : ℝ :=
  ∫ p, logOutput μ S p ∂μ.toMeasure.prod (Heat.noise K)

def value (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ p, gain μ S X p ∂μ.toMeasure.prod (Heat.noise K)

def risk (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ p, cov μ S X X p ∂μ.toMeasure.prod (Heat.noise K)

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {A : ℝ → K → Ω → ℝ}

private theorem drift_integral (hS : ∀ i, Continuous (S i)) (hV : ∀ i, Continuous (V i))
    (hi : Integrable (fun p => driftAt μ S V (atOutput S p)) (μ.toMeasure.prod (Heat.noise K))) :
    (∫ p, driftAt μ S V (atOutput S p) ∂μ.toMeasure.prod (Heat.noise K)) =
      -(∑ i, ∫ p, cov μ S (S i) (V i) p ∂μ.toMeasure.prod (Heat.noise K)) := by
  have hs := fun i => (hS i).measurable
  have hv := fun i => (hV i).measurable
  have hm := measurable_driftAt μ hs hv
  refine (exchange hs hm hi).trans ?_
  have hu (i) := integrable_cov μ hS (hS i) (hV i)
  rw [← integral_finsetSum _ (fun i _ => hu i), ← integral_neg]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  exact integral_drift (post μ S (report S p)) hS hV _

private theorem gainSlope_integral (hS : ∀ i, Continuous (S i)) (hV : ∀ i, Continuous (V i))
    (hX : Continuous X)
    (hi : Integrable (fun p => gainSlopeAt μ S V X (atOutput S p))
      (μ.toMeasure.prod (Heat.noise K))) :
    (∫ p, gainSlopeAt μ S V X (atOutput S p) ∂μ.toMeasure.prod (Heat.noise K)) =
      2 * ∑ i, ∫ p, cov μ S X (S i) p * cov μ S X (V i) p
        ∂μ.toMeasure.prod (Heat.noise K) := by
  have hs := fun i => (hS i).measurable
  have hv := fun i => (hV i).measurable
  have hm := measurable_gainSlopeAt μ hs hv hX.measurable
  refine (exchange hs hm hi).trans ?_
  have hu (i) := integrable_cov_product μ hS hX (hS i) (hV i)
  rw [← integral_finsetSum _ (fun i _ => hu i), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  have hp := post_probability μ hs (report S p)
  exact integral_gainSlope (post μ S (report S p)) hS hV hX _

theorem Line.energy_derivative (h : Line A V) (μ : ProbabilityMeasure Ω) (t : ℝ) :
    HasDerivAt (fun r => energy μ (A r))
      (-(∑ i, ∫ p, cov μ (A t) (A t i) (V i) p ∂μ.toMeasure.prod (Heat.noise K))) t := by
  obtain ⟨C, hC⟩ := h.bound t
  have hs (r : ℝ) := fun i => (h.at_time r i).measurable
  have hv := fun i => (h.velocity i).measurable
  have hm := (measurable_driftAt μ (hs t) hv).comp (measurable_atOutput (hs t))
  let F := fun r => logOutput μ (A r)
  let G := fun r p => driftAt μ (A r) V (atOutput (A r) p)
  have hu := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := {r | ∀ i x, |A r i x| ≤ C i ∧ |V i x| ≤ C i}) (x₀ := t)
    (F := F) (F' := G) (bound := envelope C) hC
    (.of_forall fun r => (measurable_logOutput μ (hs r)).aestronglyMeasurable)
    (integrable_logOutput μ (h.at_time t)) hm.aestronglyMeasurable
    (.of_forall fun p r hr => by
      have hp := post_probability μ (hs r) (report (A r) p)
      rw [Real.norm_eq_abs]
      exact drift_bound (C := C) (S := A r) (V := V) (post μ (A r) (report (A r) p)) hr p)
    (envelope_integrable μ C) (.of_forall fun p r _ => h.logOutput_derivative μ p r)
  rw [← drift_integral (h.at_time t) h.velocity hu.1]
  exact hu.2

theorem Line.value_derivative (h : Line A V) (μ : ProbabilityMeasure Ω)
    (hX : Continuous X) (t : ℝ) :
    HasDerivAt (fun r => value μ (A r) X)
      (2 * ∑ i, ∫ p, cov μ (A t) X (A t i) p * cov μ (A t) X (V i) p
        ∂μ.toMeasure.prod (Heat.noise K)) t := by
  obtain ⟨C, hC⟩ := h.bound t
  obtain ⟨D, hD⟩ := compact_bound hX
  have hs (r : ℝ) := fun i => (h.at_time r i).measurable
  have hv := fun i => (h.velocity i).measurable
  have hm := (measurable_gainSlopeAt μ (hs t) hv hX.measurable).comp (measurable_atOutput (hs t))
  let F := fun r => gain μ (A r) X
  let G := fun r p => gainSlopeAt μ (A r) V X (atOutput (A r) p)
  have hu := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := {r | ∀ i x, |A r i x| ≤ C i ∧ |V i x| ≤ C i}) (x₀ := t)
    (F := F) (F' := G) (bound := fun p => 2 * (2 * D * (2 * D * envelope C p))) hC
    (.of_forall fun r => (measurable_gain μ (hs r) hX.measurable).aestronglyMeasurable)
    (integrable_gain μ (h.at_time t) hX) hm.aestronglyMeasurable
    (.of_forall fun p r hr => by
      have hp := post_probability μ (hs r) (report (A r) p)
      rw [Real.norm_eq_abs]
      exact gainSlope_bound (C := C) (S := A r) (V := V)
        (post μ (A r) (report (A r) p)) hr hD p)
    ((((envelope_integrable μ C).const_mul _).const_mul _).const_mul _)
    (.of_forall fun p r _ => h.gain_derivative μ hX p r)
  rw [← gainSlope_integral (h.at_time t) h.velocity hX hu.1]
  exact hu.2

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
