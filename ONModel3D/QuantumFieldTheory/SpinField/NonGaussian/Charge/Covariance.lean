module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Overlap

/-! A two-window covariance estimate using positive association and three
moment bounds. The parameter k is fixed before taking a scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation

open MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {f u v : SpinConfiguration 2 → ℝ}

private theorem int (ν : ProbabilityMeasure (SpinConfiguration 2))
    {g : SpinConfiguration 2 → ℝ} (hg : Continuous g) : Integrable g ν.toMeasure :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem cov_const_mul (ν : ProbabilityMeasure (SpinConfiguration 2))
    (f u : SpinConfiguration 2 → ℝ) (c : ℝ) :
    cov ν f (fun σ => c * u σ) = c * cov ν f u := by
  simp only [cov, mul_left_comm (f _) c, integral_const_mul]
  ring

theorem cov_center (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hf : Continuous f) (hu : Continuous u) :
    cov ν f u = ∫ σ, (f σ - ∫ ω, f ω ∂ν.toMeasure) * u σ ∂ν.toMeasure := by
  simp only [cov, sub_mul]
  rw [integral_sub (by exact int ν (hf.mul hu))
    (by exact int ν (continuous_const.mul hu)), integral_const_mul]

theorem clipped_cov_le {L : ℝ} (hL : 0 ≤ L)
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ c : ℝ, |c| ≤ 1 → 0 ≤ cov ν f (fun σ => tilt L c (u σ) (v σ))) :
    |cov ν f (fun σ => clip L (u σ) * clip L (v σ))| ≤
      L * |cov ν f (fun σ => u σ + v σ)| := by
  have hc := ((continuous_clip L).comp hu).mul ((continuous_clip L).comp hv)
  have ht (c : ℝ) (h₁ : |c| ≤ 1) :
      0 ≤ L * cov ν f (fun σ => u σ + v σ) +
        c * cov ν f (fun σ => clip L (u σ) * clip L (v σ)) := by
    rw [← cov_const_mul, ← cov_const_mul,
      ← cov_add_right ν hf (by exact continuous_const.mul (hu.add hv))
        (by exact continuous_const.mul hc)]
    exact h c h₁
  have hle := mul_le_mul_of_nonneg_left
    (le_abs_self (cov ν f (fun σ => u σ + v σ))) hL
  apply abs_le.mpr
  constructor
  · linarith only [ht 1 (by norm_num), hle]
  · linarith only [ht (-1) (by norm_num), hle]

private theorem error_integral {k : ℝ} (hk : 0 < k)
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v) :
    k * |∫ σ, f σ * (u σ * v σ - clip (k^2) (u σ) * clip (k^2) (v σ)) ∂ν.toMeasure| ≤
      (∫ σ, (f σ)^4 ∂ν.toMeasure) + (∫ σ, (u σ * v σ)^2 ∂ν.toMeasure) +
        (∫ σ, (u σ)^2 ∂ν.toMeasure) + ∫ σ, (v σ)^2 ∂ν.toMeasure := by
  have hc := ((continuous_clip (k^2)).comp hu).mul ((continuous_clip (k^2)).comp hv)
  have h₁ := int ν (hf.pow 4)
  have h₂ := int ν ((hu.mul hv).pow 2)
  have h₃ := int ν (hu.pow 2)
  have h₄ := int ν (hv.pow 2)
  refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) hk.le).trans ?_
  erw [← integral_const_mul, ← integral_add h₁ h₂, ← integral_add (h₁.add h₂) h₃,
    ← integral_add ((h₁.add h₂).add h₃) h₄]
  exact integral_mono (int ν (continuous_const.mul (hf.mul ((hu.mul hv).sub hc)).abs))
    (((h₁.add h₂).add h₃).add h₄) (fun σ => product_error hk _ _ _)

theorem covariance_bound {k : ℝ} (hk : 0 < k)
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ c : ℝ, |c| ≤ 1 → 0 ≤ cov ν f (fun σ => tilt (k^2) c (u σ) (v σ))) :
    |cov ν f (fun σ => u σ * v σ)| ≤ k^2 * |cov ν f (fun σ => u σ + v σ)| +
      ((∫ σ, (f σ - ∫ ω, f ω ∂ν.toMeasure)^4 ∂ν.toMeasure) +
        (∫ σ, (u σ * v σ)^2 ∂ν.toMeasure) +
        (∫ σ, (u σ)^2 ∂ν.toMeasure) + ∫ σ, (v σ)^2 ∂ν.toMeasure) / k := by
  let w := fun σ => clip (k^2) (u σ) * clip (k^2) (v σ)
  have hw : Continuous w :=
    ((continuous_clip (k^2)).comp hu).mul ((continuous_clip (k^2)).comp hv)
  have hb := clipped_cov_le (sq_nonneg k) hf hu hv h
  have hc : Continuous (fun σ => f σ - ∫ ω, f ω ∂ν.toMeasure) := hf.sub continuous_const
  have he := error_integral (ν := ν) hk hc hu hv
  have htri (x y : ℝ) : |x| ≤ |y| + |x - y| := by
    simpa only [add_sub_cancel] using abs_add_le y (x-y)
  refine (htri _ (cov ν f w)).trans (add_le_add hb ?_)
  rw [le_div_iff₀ hk, mul_comm]
  erw [cov_center ν hf (hu.mul hv), cov_center ν hf hw,
    ← integral_sub (int ν (hc.mul (hu.mul hv))) (int ν (hc.mul hw))]
  simp only [mul_sub] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
end
