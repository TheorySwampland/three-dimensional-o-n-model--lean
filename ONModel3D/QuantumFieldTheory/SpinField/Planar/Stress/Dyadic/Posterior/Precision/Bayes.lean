module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence

/-! Evaluate posterior statistics in the joint law of all real channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

def post (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (y : K → ℝ) : Measure Ω :=
  Heat.post μ.toMeasure (signal S) 1 y

omit [Fintype K] in
theorem measurable_signal (hS : ∀ i, Measurable (S i)) : Measurable (signal S) :=
  Measurable.of_eval hS

omit [Fintype K] in
theorem measurable_report (hS : ∀ i, Measurable (S i)) : Measurable (report S) :=
  Heat.measurable_read (measurable_signal hS) _

omit [MeasurableSpace Ω] [Fintype K] in
theorem report_apply (S : K → Ω → ℝ) (p : Sample Ω K) (i : K) :
    report S p i = S i p.1 + p.2 i := by
  rw [report, Heat.read, one_smul]
  rfl

theorem post_probability (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i)) (y : K → ℝ) :
    IsProbabilityMeasure (post μ S y) :=
  Heat.probability_post μ.toMeasure (measurable_signal hS) one_pos y

def normalizer (K : Type) [Fintype K] : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ Fintype.card K

theorem normalizer_pos (K : Type) [Fintype K] : 0 < normalizer K := by
  unfold normalizer
  positivity

omit [MeasurableSpace Ω] in
theorem pdf_eq (S : K → Ω → ℝ) (y : K → ℝ) (ω : Ω) :
    Heat.pdf 1 (signal S ω) y = normalizer K * likelihood S y ω := by
  simp only [Heat.pdf, signal, normalizer, gaussianPDFReal, one_pow, Real.toNNReal_one,
    NNReal.coe_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, likelihood]

theorem density_eq (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (y : K → ℝ) :
    Heat.density μ.toMeasure (signal S) 1 y =
      normalizer K * ∫ ω, likelihood S y ω ∂μ.toMeasure := by
  simp only [Heat.density, pdf_eq, integral_const_mul]

theorem integral_post (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (y : K → ℝ) (X : Ω → ℝ) :
    (∫ ω, X ω ∂post μ S y) = posterior μ S y X := by
  rw [post, Heat.integral_post _ (measurable_signal hS) one_pos, density_eq]
  simp only [pdf_eq, mul_left_comm (X _) (normalizer K), integral_const_mul, posterior]
  rw [mul_div_mul_left _ _ (normalizer_pos K).ne']

theorem measurable_post_mean {U : Type} [MeasurableSpace U]
    (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    {y : U → K → ℝ} (hy : Measurable y) {F : U → Ω → ℝ}
    (hf : Measurable (Function.uncurry F)) :
    Measurable fun u => ∫ ω, F u ω ∂post μ S (y u) := by
  simp_rw [integral_post μ hS]
  exact measurable_posterior_with μ (S := fun _ => S) (y := y) (X := F)
    (fun i => (hS i).comp measurable_snd) (fun i => (measurable_pi_apply i).comp hy) hf

theorem measurable_mean (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (hX : Measurable X) : Measurable (mean μ S X) :=
  measurable_post_mean μ hS (measurable_report hS) (F := fun _ => X) (hX.comp measurable_snd)

/-- Average over the true hidden state by replacing it with an
independent sample from the same posterior at the current report. -/
theorem exchange (hS : ∀ i, Measurable (S i)) {F : Ω × (K → ℝ) → ℝ}
    (hf : Measurable F)
    (hi : Integrable (fun p => F (p.1, report S p)) (μ.toMeasure.prod (Heat.noise K))) :
    (∫ p, F (p.1, report S p) ∂μ.toMeasure.prod (Heat.noise K)) =
      ∫ p, ∫ x, F (x, report S p) ∂post μ S (report S p)
        ∂μ.toMeasure.prod (Heat.noise K) := by
  have hs := measurable_signal hS
  refine (Heat.integral_read_eq_integral_post hs one_pos hf hi).trans ?_
  exact integral_map (Heat.measurable_read hs 1).aemeasurable
    (Heat.integrable_integral_post hs one_pos hf hi).aestronglyMeasurable

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
