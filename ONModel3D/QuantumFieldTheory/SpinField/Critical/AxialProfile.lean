module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Spectrum

/-! One-dimensional frequency comparison from infrared/scale.md (4).
The profile uses the same normalization as the Lebesgue density. The
factor 3 converts the sup norm to an upper bound for the one-norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open Filter MeasureTheory QFTInfra.Foundation Set

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {w : Point 2 → ℝ}
  {F : ℝ → ℝ} {n : ℕ}

structure AxialProfile (w : Point 2 → ℝ) (F : ℝ → ℝ) : Prop where
  nonneg : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ F t
  decreasing : AntitoneOn F (Ioc 0 1)
  weighted : MonotoneOn (fun t => t^2 * F t) (Ioc 0 1)
  upper : ∀ᵐ p ∂(volume : Measure (Point 2)), 0 < ‖p‖ → w p ≤ F (min 1 ‖p‖)
  lower : ∀ᵐ p ∂(volume : Measure (Point 2)), 0 < ‖p‖ → ‖p‖ ≤ 1/3 →
    F (3 * ‖p‖) ≤ 4 * w p

theorem ae_frequency_pos : ∀ᵐ p ∂(volume : Measure (Point 2)), 0 < ‖p‖ := by
  simp [ae_iff, norm_pos_iff]

theorem inv_scale_mem (hn : 0 < n) : (n:ℝ)⁻¹ ∈ Ioc (0:ℝ) 1 := by
  exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast hn)⟩

theorem AxialProfile.low (h : AxialProfile w F) (hn : 0 < n) :
    ∀ᵐ p ∂(volume : Measure (Point 2)), ‖p‖ ≤ 1/3 →
      F (n:ℝ)⁻¹ ≤ 36 * (1 + ((n:ℝ) * ‖p‖)^2) * w p := by
  filter_upwards [h.lower,ae_frequency_pos] with p hp hpos hr
  have ha : 3 * ‖p‖ ∈ Ioc (0:ℝ) 1 := ⟨by positivity, by linarith⟩
  have hl := hp hpos hr
  have hw : 0 ≤ w p := by linarith [h.nonneg _ ha]
  rcases le_total (3 * ‖p‖) (n:ℝ)⁻¹ with ht | ht
  · apply (h.decreasing ha (inv_scale_mem hn) ht).trans
    exact hl.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((n:ℝ)*‖p‖)]) hw)
  · have hh := h.weighted (inv_scale_mem hn) ha ht
    change (n:ℝ)⁻¹ ^ 2 * F (n:ℝ)⁻¹ ≤ (3 * ‖p‖)^2 * F (3 * ‖p‖) at hh
    have hn' : (n:ℝ) ≠ 0 := by positivity
    calc
      _ = (n:ℝ)^2 * ((n:ℝ)⁻¹ ^ 2 * F (n:ℝ)⁻¹) := by
        rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hn',one_pow,one_mul]
      _ ≤ (n:ℝ)^2 * ((3 * ‖p‖)^2 * (4 * w p)) := by
        exact mul_le_mul_of_nonneg_left
          (hh.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg _))) (sq_nonneg _)
      _ ≤ _ := by linarith only [hw]

theorem AxialProfile.lowFrequency_of_susceptibility
    (h : AxialProfile w F) (hs : SpinSpectrum ν w) {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ n : ℕ, 0 < n → susceptibility ν n ≤ C * F (n:ℝ)⁻¹) :
    LowFrequencyBound ν (C * 36) (1/3) := by
  apply hs.lowFrequency (by positivity)
  intro n hn
  filter_upwards [h.low hn] with p hp hpr
  exact (hx n hn).trans ((mul_le_mul_of_nonneg_left (hp hpr) hC).trans_eq (by ring))

/-- Bound the density by the profile at the chosen scale, with only
an inverse-square term on the inner ball. -/
theorem AxialProfile.high (h : AxialProfile w F) (hn : 0 < n) :
    ∀ᵐ p ∂(volume : Measure (Point 2)),
      w p ≤ F (n:ℝ)⁻¹ + (Metric.closedBall 0 (n:ℝ)⁻¹).indicator
        (fun p : Point 2 => (n:ℝ)⁻¹ ^ 2 * F (n:ℝ)⁻¹ * (‖p‖^2)⁻¹) p := by
  filter_upwards [h.upper,ae_frequency_pos] with p hp hpos
  have hi := inv_scale_mem hn
  by_cases hball : p ∈ Metric.closedBall (0 : Point 2) (n:ℝ)⁻¹
  · rw [Set.indicator_of_mem hball]
    have hr : ‖p‖ ≤ (n:ℝ)⁻¹ := by simpa [Metric.mem_closedBall] using hball
    refine (hp hpos).trans (le_add_of_nonneg_of_le (h.nonneg _ hi) ?_)
    rw [min_eq_right (hr.trans hi.2),← div_eq_mul_inv, le_div_iff₀ (by positivity),mul_comm]
    exact h.weighted ⟨hpos,hr.trans hi.2⟩ hi hr
  · rw [Set.indicator_of_notMem hball,add_zero]
    have hr : (n:ℝ)⁻¹ < ‖p‖ := by simpa [Metric.mem_closedBall] using hball
    exact (hp hpos).trans (h.decreasing hi ⟨lt_min zero_lt_one hpos,min_le_left _ _⟩
      (le_min hi.2 hr.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
