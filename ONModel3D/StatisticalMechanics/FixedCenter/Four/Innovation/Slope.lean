module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation.Moment
import Mathlib.Tactic

/-! The supporting affine bound to the likelihood yields both signs of the
weighted first variation from the right derivative of the scalar envelope. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation

open MeasureTheory ProbabilityTheory Filter Mesh
open scoped Topology NNReal

variable {ι : Type} [Fintype ι] {m : ℕ} {Δ r L : ℝ}
  {v : Sample m ι} {D F : Sample m ι → ℝ}

theorem slope_le {I C M A : ℝ} (hΔ : 0 < Δ)
    (h : ∀ᶠ r : ℝ in 𝓝 0, r/Δ*I - r^2*C + M ≤ Real.exp (L*|r|)*M + |r| * A) :
    |I| ≤ Δ * (L*M + A) := by
  have hd : HasDerivAt (fun r => Real.exp (L*r)) L 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul L).exp
  have ht : Tendsto (fun r : ℝ => (Real.exp (L*r)-1)/r) (𝓝[>] 0) (𝓝 L) := by
    simpa only [smul_eq_mul,zero_add,mul_zero,Real.exp_zero,div_eq_inv_mul] using
      hd.tendsto_slope_zero_right
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl := (((ht.mul_const M).add_const A).add (hr.mul_const C))
  rw [zero_mul,add_zero] at hl
  rw [mul_comm Δ, ← div_le_iff₀ hΔ]
  refine ge_of_tendsto hl ?_
  filter_upwards [small_pair h] with r ⟨hu,h₁,h₂⟩
  rw [abs_of_pos hu] at h₁
  rw [abs_neg,abs_of_pos hu,neg_sq,neg_div] at h₂
  have hh : r / Δ * |I| - r^2*C + M ≤ Real.exp (L*r)*M + r*A := by
    rcases le_total 0 I with hh | hh
    · rwa [abs_of_nonneg hh]
    rw [abs_of_nonpos hh, mul_neg, ← neg_mul]
    exact h₂
  apply le_of_mul_le_mul_left _ hu
  change r * (|I| / Δ) ≤ r * (((Real.exp (L*r)-1)/r)*M + A + r*C)
  rw [← mul_div_assoc, mul_add, mul_add, ← mul_assoc r (_ / r) M, mul_div_cancel₀ _ hu.ne']
  rw [div_mul_eq_mul_div] at hh
  linarith only [hh]

theorem ShiftBound.integral_pairing (h : ShiftBound v L D F)
    (hΔ : 0 < Δ) (hd : Measurable D) (h₀ : ∀ W, 0 ≤ D W)
    (hD : Integrable D (law m ι Δ)) (hF : Integrable F (law m ι Δ)) :
    |∫ W, pairing v W * D W ∂law m ι Δ| ≤
      Δ * (L * (∫ W, D W ∂law m ι Δ) + ∫ W, F W ∂law m ι Δ) := by
  have hi := h.integrable_pairing hΔ hd h₀ hD hF
  refine slope_le (C := pairing v v / (2*Δ) * ∫ W, D W ∂law m ι Δ) hΔ ?_
  filter_upwards [h.exponential hΔ hd h₀ hD hF] with r hr
  have h₁ := hi.const_mul (r/Δ)
  have h₂ := hD.const_mul (r^2/(2*Δ)*pairing v v)
  have h₃ := (integral_mono ((h₁.sub h₂).add hD) hr.1 fun W =>
    (show r/Δ*(pairing v W*D W) - r^2/(2*Δ)*pairing v v*D W + D W ≤
      Real.exp (exponent Δ v r W) * D W from by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right
          (Real.add_one_le_exp (exponent Δ v r W)) (h₀ W))
        unfold exponent
        exact le_of_eq (by ring))).trans hr.2
  erw [integral_add (h₁.sub h₂) hD, integral_sub h₁ h₂, integral_const_mul,
    integral_const_mul] at h₃
  exact le_trans (le_of_eq (by ring)) h₃

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Innovation
end
