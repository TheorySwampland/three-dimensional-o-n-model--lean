module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Response

/-!
# Positive-distance replacement and the two constant units

For each cubic part the finite comparison, antipodal bound and true
lattice estimates give the small error used by the separated Ward
tests. Once those tests determine the response, the measured factor
converges and the prediction estimate holds with the constant unit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Filter MeasureTheory
open scoped Topology

variable {p : Part} {Y : ℕ → Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Δ B ε C : ℝ} {z : Spacing → Spacing} {D : Calibration}

namespace TrueResponse

/-- Quantitative form of the fixed-distance replacement on a specified report schedule. -/
theorem local_estimate {h : ℕ → ℝ} {a δ A b G q : ℝ}
    (hh : ReportScaleBound h a δ) (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hA : 0 < A) (hb : 0 ≤ b)
    (hY : ∀ᶠ n in atTop, IntegrableProbe p (Y n) ∧
      DependsOn (Y n) (box (reportRadius h A b n) : Set Site))
    (hG : 0 < G)
    (hstart : ∀ᶠ n in atTop, h n ^ 3 * prediction (Y n) (reportRadius h A b n) ≤
      G * (1 + Real.log (1 / h n)) ^ q)
    (hε : 0 < ε) (hp : PredictionComparison (Admissible p))
    (he : UniformElimination (IntegrableProbe p) (integrableCoefficient (D.coefficient p))
      (template Δ B z (D.base p) (polarization p)) ε (ε / 2))
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 *
      prediction (responseResidual Δ B z D p Y n) ⌊ρ * n⌋₊ ≤ E * h n ^ (ε / 2 / 2) := by
  refine he.local_prediction (X := responseTemplate Y) (p := b) (q := q)
    hp.extend hε.le (half_pos hε) hh (show 0 < 2 * A by positivity) hG
    (hh.tendsto_radius hA hb ht) ?_ ?_ ?_ ρ hρ
  · simpa only [one_mul, Nat.cast_one] using hh.radius_upper hA hb ht 1
  · exact hY.mono fun _ hn => ⟨hn.1.smul _, responseTemplate_dependsOn hn.2⟩
  filter_upwards [hstart, eventually_gt_atTop 0] with n hn hn'
  rw [mul_pow, mul_comm ((n : ℝ) ^ 3), mul_assoc, responseTemplate_prediction Y hn']
  exact hn

/-- The residual is integrable, supported strictly inside every fixed
positive fraction, and negligible after multiplication by the cube of
the reference length. All three conclusions concern the same sequence. -/
theorem small (h : TrueResponse p Y) (hcal : Calibrated ν Δ B z D)
    (hε : 0 < ε) (hf : FiniteComparison ν Δ p ε C) (hm : MeterBound ν Δ p ε)
    (hp : PredictionComparison (Admissible p)) :
    (∀ᶠ n in atTop, IntegrableProbe p (responseResidual Δ B z D p Y n)) ∧
      ∀ ρ : ℝ, 0 < ρ →
        (∀ᶠ n : ℕ in atTop,
          DependsOn (responseResidual Δ B z D p Y n) (box (⌊ρ * n⌋₊ - 1) : Set Site)) ∧
        Tendsto (fun n : ℕ => (n : ℝ) ^ 3 * prediction (responseResidual Δ B z D p Y n)
          ⌊ρ * n⌋₊) atTop (𝓝 0) := by
  refine ⟨h.residual_integrable Δ B z D, fun ρ hρ => ⟨h.residual_support Δ B z D ρ hρ, ?_⟩⟩
  obtain ⟨_, _, _, _, _, hh, ht, hA, hb, hY, ⟨_, _, hG, hstart⟩, _⟩ := h
  exact hh.tendsto_prediction (Y := responseResidual Δ B z D p Y) (half_pos (half_pos hε))
    (local_estimate hh ht hA hb hY hG hstart hε hp
      (integrable_estimates hcal hε hf hm hp).2 ρ hρ)

end TrueResponse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
