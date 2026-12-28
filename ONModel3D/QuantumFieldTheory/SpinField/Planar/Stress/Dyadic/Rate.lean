module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Result

/-!
# Quantitative approximation by a constant-normalized template

Only the response coefficient receives a rate. The reference bound
uses the qualitative convergence of the measured factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

variable {p : Part} {Y : ℕ → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Δ B ε C : ℝ} {z : Spacing → Spacing} {D : Calibration}

namespace TrueResponse

private theorem reference_bound (hcal : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ p ε C) {l : ℝ} (hl : 0 < l)
    (hw : Tendsto (D.factor p) atTop (𝓝 l)) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 *
      prediction (template Δ B z (D.base p) (polarization p)) n ≤ A := by
  obtain ⟨H, _, _, t, ht, hr, he⟩ := hcal.reference hε hf
  have hH := ht.height
  refine ⟨2 * H * (l + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t, hw.eventually_le_const (lt_add_one l)]
    with n hn hn'
  rw [he n hn] at hn'
  exact ((hr.bound _ hn).last (hr.start.trans hn)
    (hr.radius.trans_le (hr.start.trans hn))).trans
      (mul_le_mul_of_nonneg_left hn' (by positivity))

/-- Formula (7) under the normalization supplied by the two velocity
tests. Every fixed distance uses the same positive limiting factor. -/
theorem limit_and_rate (h : TrueResponse p Y) (hcal : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : FiniteComparison ν Δ p ε C) (hm : MeterBound ν Δ p ε)
    (hp : PredictionComparison (Admissible p))
    (hward : Tendsto (fun n => responseCoefficient D p Y n * D.factor p n) atTop (𝓝 1)) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (D.factor p) atTop (𝓝 l) ∧
      Tendsto (responseCoefficient D p Y) atTop (𝓝 l⁻¹) ∧
      ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧
        (∃ E : ℝ, 0 < E ∧ ∀ᶠ n in atTop,
          |responseCoefficient D p Y n - l⁻¹| ≤ E * stretchedError a δ n) ∧
        ∀ ρ : ℝ, 0 < ρ → ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
          prediction (Y n + ((n : ℝ) ^ 3 / l) • template Δ B z (D.base p) (polarization p))
            ⌊ρ * n⌋₊ ≤ E * stretchedError a δ n := by
  obtain ⟨hd, he⟩ := integrable_estimates hcal hε hf hm hp
  have hnorm := h.normalized
  have hins := h.inside
  obtain ⟨g, a, δ, _, _, hh, ht, hA, hb, hY, ⟨_, _, hG, hstart⟩, θ, K, hθ, hK, hstep⟩ := h
  have hws : (∀ n, 0 < D.factor p n) ∧ Slow (D.factor p) := by
    obtain ⟨_, _, h⟩ := hcal
    exact ⟨(h p).1, (h p).2.2.1⟩
  obtain ⟨F, hF, hdiff⟩ := hd.adjacent (e := fun n => g n ^ θ) hws.1 hws.2 hnorm hins
    ⟨K, hK, hstep⟩
  obtain ⟨l, hl, hw, hc, hr⟩ := hh.exists_factor_limit hθ hws.1 hward hF hdiff
  have hη := half_pos (half_pos hε)
  have ha := hh.amplitude
  refine ⟨l, hl, hw, hc, min (a * (ε / 2 / 2)) (a * θ / 2), δ, by positivity, hh.exponent, ?_, ?_⟩
  · obtain ⟨E, hE, hrate⟩ := hr
    refine ⟨E, hE, ?_⟩
    filter_upwards [hrate, eventually_gt_atTop 0] with n hn hn'
    exact hn.trans (mul_le_mul_of_nonneg_left
      (stretchedError_antitone (min_le_right _ _) hn') hE.le)
  intro ρ hρ
  have hmeas : ∀ᶠ n in atTop, Measurable (Y n) := hY.mono fun _ hn => hn.1.measurable
  exact prediction_replacement_rate hh hη hρ hmeas (template_bounded ..)
    (reference_bound hcal hε hf hl hw) hr
    (local_estimate hh ht hA hb hY hG hstart hε hp he ρ hρ)

end TrueResponse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
