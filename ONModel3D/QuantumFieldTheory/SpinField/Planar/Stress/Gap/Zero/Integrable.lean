module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Zero.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Response

/-!
# Vanishing estimates for integrable responses

The zero functional satisfies the dual bound in every cubic sector.
Consequently the orbit cutoffs for integrable probes transfer the full
envelope estimate. The positive gain above degree three absorbs the
logarithmic losses in both the starting size and the support radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction Filter
open scoped Topology

variable {c : Part} {p : ℝ}

namespace ZeroAt

private theorem zero_dual (c : Part) :
    HasDualBound (Admissible c) (fun _ => 0) (fun _ => 1) := by
  refine ⟨fun _ _ hX hY => ⟨hX.sub hY, (sub_zero _).symm⟩, 1, one_pos, ?_⟩
  filter_upwards with n X _ _
  rw [abs_zero, zero_mul, one_mul]
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (prediction_nonneg _ _)

/-- Approximation uses a single orbit cutoff for each finite interval
and leaves the entire exponent unchanged. -/
theorem integrable_elimination (h : ZeroAt c p) :
    UniformElimination (IntegrableProbe c) (fun _ => 0) 0 (p - 3) (p - 3) := by
  have he := h.elimination.extend (zero_dual c) (fun _ => one_pos)
    (IsBoundedObservable.of_continuous continuous_const)
  simpa only [UniformElimination, smul_zero, sub_zero] using he

theorem local_estimate (hz : ZeroAt c p) (hp : 3 < p)
    (hc : PredictionComparison (Admissible c)) {Y : ℕ → Observable}
    {h : ℕ → ℝ} {a δ A b G q : ℝ}
    (hh : ReportScaleBound h a δ) (ht : Tendsto (fun n : ℕ => (n : ℝ) * h n) atTop atTop)
    (hA : 0 < A) (hb : 0 ≤ b)
    (hY : ∀ᶠ n in atTop, IntegrableProbe c (Y n) ∧
      DependsOn (Y n) (box (reportRadius h A b n) : Set Site))
    (hG : 0 < G)
    (hstart : ∀ᶠ n in atTop, h n ^ 3 * prediction (Y n) (reportRadius h A b n) ≤
      G * (1 + Real.log (1 / h n)) ^ q) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 3 * prediction (responseTemplate Y n) ⌊ρ * n⌋₊ ≤ E * h n ^ ((p - 3) / 2) := by
  have hε := sub_pos.mpr hp
  have he := hz.integrable_elimination.local_prediction
    (X := responseTemplate Y) (p := b) (q := q) hc.extend hε.le hε hh
    (show 0 < 2 * A by positivity) hG (hh.tendsto_radius hA hb ht)
    (by simpa only [one_mul, Nat.cast_one] using hh.radius_upper hA hb ht 1)
    (hY.mono fun _ hn => ⟨hn.1.smul _, responseTemplate_dependsOn hn.2⟩)
    (by
      filter_upwards [hstart, eventually_gt_atTop 0] with n hn hn'
      rw [mul_pow, mul_comm ((n : ℝ) ^ 3), mul_assoc, responseTemplate_prediction Y hn']
      exact hn) ρ hρ
  simpa only [smul_zero, sub_zero] using he

end ZeroAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
