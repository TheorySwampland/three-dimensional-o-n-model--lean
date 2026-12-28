module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Algebra
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Line

/-! Differentiate at a fixed hidden sample and fixed Gaussian noise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω K : Type} [MeasurableSpace Ω] [Fintype K]
    {μ : ProbabilityMeasure Ω} {S V : K → Ω → ℝ} {X Y : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem likelihood_relative (S : K → Ω → ℝ) (p : Sample Ω K) :
    likelihood (relative S p.1) p.2 = likelihood S (report S p) := by
  funext ω
  have h (i) : p.2 i - relative S p.1 i ω = report S p i - S i ω := by
    rw [relative, report_apply]
    ring
  simp only [likelihood, h]

omit [MeasurableSpace Ω] in
theorem score_relative (S V : K → Ω → ℝ) (p : Sample Ω K) :
    totalScore (relative S p.1) (relative V p.1) p.2 = slope S V (report S p) p.1 := by
  funext ω
  have h (i) : p.2 i - relative S p.1 i ω = report S p i - S i ω := by
    rw [relative, report_apply]
    ring
  simp only [totalScore, slope, h]
  rfl

theorem posterior_relative (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (p : Sample Ω K) (X : Ω → ℝ) :
    posterior μ (relative S p.1) p.2 X = ∫ ω, X ω ∂post μ S (report S p) := by
  rw [integral_post μ hS]
  simp only [posterior, likelihood_relative]

def logOutput (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (p : Sample Ω K) : ℝ :=
  Real.log (Heat.density μ.toMeasure (signal S) 1 (report S p))

def gain (μ : ProbabilityMeasure Ω) (S : K → Ω → ℝ) (X : Ω → ℝ) (p : Sample Ω K) : ℝ :=
  2 * X p.1 * mean μ S X p - mean μ S X p ^ 2

theorem logOutput_eq (μ : ProbabilityMeasure Ω) (hS : ∀ i, Measurable (S i))
    (p : Sample Ω K) : logOutput μ S p =
      Real.log (normalizer K) +
      Real.log (∫ ω, likelihood (relative S p.1) p.2 ω ∂μ.toMeasure) := by
  rw [logOutput, density_eq, Real.log_mul (normalizer_pos K).ne'
    (evidence_pos μ hS _).ne', likelihood_relative]

variable [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    {A : ℝ → K → Ω → ℝ}

omit [MeasurableSpace Ω] [OpensMeasurableSpace Ω] [CompactSpace Ω] in
theorem continuous_slope (hS : ∀ i, Continuous (S i)) (hV : ∀ i, Continuous (V i))
    (y : K → ℝ) (x : Ω) : Continuous (slope S V y x) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.sub (hS i)).mul ((hV i).sub continuous_const)

theorem Line.logOutput_derivative (h : Line A V) (μ : ProbabilityMeasure Ω)
    (p : Sample Ω K) (t : ℝ) :
    HasDerivAt (fun r => logOutput μ (A r) p)
      (drift (post μ (A t) (report (A t) p)) (A t) V (report (A t) p) p.1) t := by
  have hs (r : ℝ) := fun i => (h.at_time r i).measurable
  have hr := h.relative p.1
  have hd := hasDerivAt_log_evidence (hr.family μ) (hr.velocity_family μ) hr.derivative p.2 t
  rw [score_relative, posterior_relative μ (hs t)] at hd
  simp_rw [fun r => logOutput_eq μ (hs r) p]
  exact hd.const_add _

theorem Line.mean_derivative (h : Line A V) (μ : ProbabilityMeasure Ω)
    (hX : Continuous X) (p : Sample Ω K) (t : ℝ) :
    HasDerivAt (fun r => mean μ (A r) X p)
      (response (post μ (A t) (report (A t) p)) (A t) V X (report (A t) p) p.1) t := by
  have hs (r : ℝ) := fun i => (h.at_time r i).measurable
  have hr := h.relative p.1
  have hd := hasDerivAt_posterior (X := fun _ => X) (Y := fun _ _ => 0)
    (hr.family μ) (hr.velocity_family μ) (Family.fixed (window_of_continuous μ hX))
    (Family.fixed (Window.const μ 0)) hr.derivative (fun r ω => hasDerivAt_const r (X ω)) p.2 t
  have he (r : ℝ) :
      posterior μ (Precision.relative (A r) p.1) p.2 X = mean μ (A r) X p :=
    posterior_relative μ (hs r) p X
  simp_rw [he] at hd
  rw [score_relative, posterior_relative μ (hs t), posterior_relative μ (hs t),
    posterior_relative μ (hs t), integral_zero, zero_add] at hd
  let P := post μ (A t) (report (A t) p)
  have hp : IsProbabilityMeasure P := post_probability μ (hs t) _
  have hg := continuous_slope (h.at_time t) h.velocity (report (A t) p) p.1
  rw [response, centered_mul P hX hg]
  exact hd

/-- At a posterior mean the residual has conditional mean zero. The
value below has the same expectation as the squared posterior mean. -/
theorem Line.gain_derivative (h : Line A V) (μ : ProbabilityMeasure Ω)
    (hX : Continuous X) (p : Sample Ω K) (t : ℝ) :
    HasDerivAt (fun r => gain μ (A r) X p)
      (gainSlope (post μ (A t) (report (A t) p)) (A t) V X (report (A t) p) p.1) t := by
  have hm := h.mean_derivative μ hX p t
  unfold gain
  convert (hm.const_mul (2 * X p.1)).fun_sub (hm.fun_pow 2) using 1
  simp only [gainSlope, centered, mean, post, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
