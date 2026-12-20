module

public import ONModel3D.Definition
public import MaximalCorrelation.Bound
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bilinear complex correlations of two finite spin readings. Apply the
real maximal-correlation theorem to all four pairs of real coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (covariance_sq_le IsReflectionPositiveState
  maximal_correlation_bound_explicit)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F G : SpinConfiguration N → ℂ} {K : ℝ}

def cross (ν : ProbabilityMeasure (SpinConfiguration N)) (F G : SpinConfiguration N → ℂ) : ℂ :=
  (∫ σ, F σ * G σ ∂ν.toMeasure) -
    (∫ σ, F σ ∂ν.toMeasure) * (∫ σ, G σ ∂ν.toMeasure)

def meanSquare (ν : ProbabilityMeasure (SpinConfiguration N)) (F : SpinConfiguration N → ℂ) : ℝ :=
  ∫ σ, ‖F σ‖^2 ∂ν.toMeasure

theorem meanSquare_nonneg (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : SpinConfiguration N → ℂ) : 0 ≤ meanSquare ν F :=
  integral_nonneg fun _ => sq_nonneg _

private theorem part_variance (ν : ProbabilityMeasure (SpinConfiguration N)) (hf : Continuous F)
    (p : ℂ → ℝ) (hp : Continuous p) (hb : ∀ z, |p z| ≤ ‖z‖) :
    variance (p ∘ F) ν.toMeasure ≤ meanSquare ν F := by
  apply (variance_le_expectation_sq (hp.comp hf).aestronglyMeasurable).trans
  refine integral_mono (((hp.comp hf).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)) fun σ => ?_
  simpa using pow_le_pow_left₀ (abs_nonneg _) (hb (F σ)) 2

private theorem read_L2 (ν : ProbabilityMeasure (SpinConfiguration N))
    {X : SpinConfiguration N → ℝ} (hx : Continuous X) : MemLp X 2 ν.toMeasure :=
  hx.memLp_of_hasCompactSupport (.of_compactSpace _)

private theorem read_integrable (ν : ProbabilityMeasure (SpinConfiguration N))
    {X : SpinConfiguration N → ℝ} (hx : Continuous X) : Integrable X ν.toMeasure :=
  hx.integrable_of_hasCompactSupport (.of_compactSpace _)

private theorem cross_bound (hf : Continuous F) (hg : Continuous G) (hk : 0 ≤ K)
    (h : ∀ p q : ℂ → ℝ, Continuous p → Continuous q →
      |covariance (p ∘ F) (q ∘ G) ν.toMeasure| ≤ K *
        Real.sqrt (variance (p ∘ F) ν.toMeasure * variance (q ∘ G) ν.toMeasure)) :
    ‖cross ν F G‖ ≤ 4 * K * Real.sqrt (meanSquare ν F * meanSquare ν G) := by
  let B := K * Real.sqrt (meanSquare ν F * meanSquare ν G)
  have hb (p q : ℂ → ℝ) (hp : Continuous p) (hq : Continuous q)
      (h1 : ∀ z, |p z| ≤ ‖z‖) (h2 : ∀ z, |q z| ≤ ‖z‖) :
      |covariance (p ∘ F) (q ∘ G) ν.toMeasure| ≤ B :=
    (h p q hp hq).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul (part_variance ν hf p hp h1) (part_variance ν hg q hq h2)
        (variance_nonneg _ _) (meanSquare_nonneg _ _))) hk)
  have hRe {X : SpinConfiguration N → ℂ} (hx : Continuous X) :
      (∫ σ, X σ ∂ν.toMeasure).re = ∫ σ, (X σ).re ∂ν.toMeasure :=
    (Complex.reCLM.integral_comp_comm
      (hx.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have hIm {X : SpinConfiguration N → ℂ} (hx : Continuous X) :
      (∫ σ, X σ ∂ν.toMeasure).im = ∫ σ, (X σ).im ∂ν.toMeasure :=
    (Complex.imCLM.integral_comp_comm
      (hx.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  have h1 := Complex.continuous_re.comp hf
  have h2 := Complex.continuous_im.comp hf
  have h3 := Complex.continuous_re.comp hg
  have h4 := Complex.continuous_im.comp hg
  have hfg : Continuous fun σ => F σ * G σ := hf.mul hg
  have hr : (cross ν F G).re = covariance (Complex.re ∘ F) (Complex.re ∘ G) ν.toMeasure -
      covariance (Complex.im ∘ F) (Complex.im ∘ G) ν.toMeasure := by
    rw [covariance_eq_sub (read_L2 ν h1) (read_L2 ν h3),
      covariance_eq_sub (read_L2 ν h2) (read_L2 ν h4),cross,Complex.sub_re,hRe hfg,
      Complex.mul_re,hRe hf,hRe hg,hIm hf,hIm hg]
    simp only [Complex.mul_re,Function.comp_apply,Pi.mul_apply]
    have hsub := integral_sub (read_integrable ν (h1.mul h3)) (read_integrable ν (h2.mul h4))
    simp only [Function.comp_apply,Pi.mul_apply] at hsub
    rw [hsub]
    ring
  have hi : (cross ν F G).im = covariance (Complex.re ∘ F) (Complex.im ∘ G) ν.toMeasure +
      covariance (Complex.im ∘ F) (Complex.re ∘ G) ν.toMeasure := by
    rw [covariance_eq_sub (read_L2 ν h1) (read_L2 ν h4),
      covariance_eq_sub (read_L2 ν h2) (read_L2 ν h3),cross,Complex.sub_im,hIm hfg,
      Complex.mul_im,hRe hf,hRe hg,hIm hf,hIm hg]
    simp only [Complex.mul_im,Function.comp_apply,Pi.mul_apply]
    have hadd := integral_add (read_integrable ν (h1.mul h4)) (read_integrable ν (h2.mul h3))
    simp only [Function.comp_apply,Pi.mul_apply] at hadd
    rw [hadd]
    ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [hr,hi]
  have hR := Complex.continuous_re
  have hI := Complex.continuous_im
  have hr' := Complex.abs_re_le_norm
  have hi' := Complex.abs_im_le_norm
  refine (add_le_add ((abs_sub _ _).trans (add_le_add (hb _ _ hR hR hr' hr')
    (hb _ _ hI hI hi' hi'))) ((abs_add_le _ _).trans (add_le_add
    (hb _ _ hR hI hr' hi') (hb _ _ hI hR hi' hr')))).trans_eq ?_
  unfold B
  ring

theorem cross_le (ν : ProbabilityMeasure (SpinConfiguration N))
    (hf : Continuous F) (hg : Continuous G) :
    ‖cross ν F G‖ ≤ 4 * Real.sqrt (meanSquare ν F * meanSquare ν G) := by
  rw [← mul_one (4:ℝ)]
  apply cross_bound hf hg zero_le_one
  intro p q hp hq
  rw [one_mul,Real.le_sqrt (abs_nonneg _) (mul_nonneg (variance_nonneg _ _) (variance_nonneg _ _)),
    sq_abs]
  exact covariance_sq_le (read_L2 ν (hp.comp hf)) (read_L2 ν (hq.comp hg))

theorem cross_le_of_separated (hr : IsReflectionPositiveState ν.toMeasure)
    (hf : Continuous F) (hg : Continuous G) {x y : Site} {r : ℕ}
    (hF : DependsOn F (Metric.closedBall x r)) (hG : DependsOn G (Metric.closedBall y r))
    (hd : 4 * (1 + (r:ℝ)) ≤ dist x y) :
    ‖cross ν F G‖ ≤ 4 * (300 * (1 + (r:ℝ)) / dist x y) *
      Real.sqrt (meanSquare ν F * meanSquare ν G) := by
  apply cross_bound hf hg (by positivity)
  intro p q hp hq
  have h := maximal_correlation_bound_explicit (Spin N) ν.toMeasure hr x y r r
    (by simpa only [max_self] using hd) (p ∘ F) (q ∘ G)
    ⟨(hp.comp hf).measurable, read_L2 ν (hp.comp hf), fun _ _ he => congrArg p (hF he)⟩
    ⟨(hq.comp hg).measurable, read_L2 ν (hq.comp hg), fun _ _ he => congrArg q (hG he)⟩
  rwa [Real.sqrt_mul_self (by positivity : 0 ≤ 1+(r:ℝ))] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
