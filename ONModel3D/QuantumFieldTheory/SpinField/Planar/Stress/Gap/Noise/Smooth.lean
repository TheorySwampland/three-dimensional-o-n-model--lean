module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Weak

/-!
# Uniform disappearance after the fixed report noise

A single quadratic weight controls the complement of a compact ball.
On that ball it suffices to test finitely many smoothed functions.
Neither the selected report test nor its sign has to converge.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BoundedContinuousFunction

variable {m : ℕ} {noise : ProbabilityMeasure ℝ} {w : (Fin m → ℝ) → ℝ}

open Metric
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable}
    {S : SpinConfiguration 2 → (Fin m → ℝ)} {B : ℝ}

variable {P : ℕ → Observable} {Y : ℕ → SpinConfiguration 2 → (Fin m → ℝ)}

private theorem outside_weight {x : Fin m → ℝ} {d : ℝ} (hd : 0 < d)
    (hx : x ∉ closedBall (0 : Fin m → ℝ) (2 / d)) :
    2 ≤ d * (1 + ‖x‖ ^ 2) := by
  have h := lt_of_not_ge (mt mem_closedBall.mpr hx)
  rw [dist_zero_right, div_lt_iff₀ hd, mul_comm] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [sq_nonneg (‖x‖ - 1)]) hd.le)

private theorem smooth_stable (hn : noise.toMeasure ≪ volume) (hw : Test w 1)
    {q : (Fin m → ℝ) → ℝ} (hq : Test q 1) {d : ℝ} (hd : 0 < d)
    (he : ∀ x ∈ closedBall (0 : Fin m → ℝ) (2 / d), dist (smooth noise q x)
      (smooth noise w x) < d)
    (hX : IsBoundedObservable X) (hS : Continuous S)
    (hb : (∫ σ, |X σ| * momentWeight S σ ∂ν.toMeasure) ≤ B) :
    |(∫ σ, X σ * smooth noise q (S σ) ∂ν.toMeasure) -
      (∫ σ, X σ * smooth noise w (S σ) ∂ν.toMeasure)| ≤ d * B := by
  have hi {v : (Fin m → ℝ) → ℝ} (hv : Test v 1) :=
    (hX.mul (.of_continuous ((continuous_smooth hn hv).comp hS))).integrable ν
  erw [← integral_sub (hi hq) (hi hw)]
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hd.le)
  rw [← integral_const_mul]
  refine integral_mono ((hi hq).sub (hi hw)).abs
    ((momentWeight_integrable ν hX hS).const_mul d) fun σ => ?_
  change |X σ * smooth noise q (S σ) - X σ * smooth noise w (S σ)| ≤ _
  rw [← mul_sub, abs_mul, ← Real.dist_eq, mul_left_comm d]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  by_cases hx : S σ ∈ closedBall (0 : Fin m → ℝ) (2 / d)
  · exact (he _ hx).le.trans (le_mul_of_one_le_right hd.le
      (le_add_of_nonneg_right (sq_nonneg _)))
  exact (smooth_two noise hq hw _ _).trans (outside_weight hd hx)

theorem Oscillatory.smooth_zero (h : Oscillatory ν P Y)
    (hP : ∀ k, IsBoundedObservable (P k)) (hY : ∀ k, Continuous (Y k))
    (hB : 0 ≤ B) (hb : ∀ᶠ k in atTop,
      (∫ σ, |P k σ| * momentWeight (Y k) σ ∂ν.toMeasure) ≤ B)
    (hn : noise.toMeasure ≪ volume) {e : ℝ} (he : 0 < e) :
    ∀ᶠ k in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
      |∫ σ, P k σ * smooth noise w (Y k σ) ∂ν.toMeasure| ≤ e := by
  let d := e / 2 / (B + 1)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d * B ≤ e / 2 := by
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : B + 1 ≠ 0))
  refine uniform_smooth hn (isCompact_closedBall (0 : Fin m → ℝ) (2 / d)) hd ?_
  intro w hw
  have ht := h.weak hP hY hB hb (smoothed hn hw)
  filter_upwards [hb, Metric.tendsto_nhds.mp ht (e / 2) (half_pos he)] with k hk hk' q hq hqw
  rw [Real.dist_eq, sub_zero] at hk'
  have hw' : |∫ σ, P k σ * smooth noise w (Y k σ) ∂ν.toMeasure| < e / 2 := hk'
  have hdiff := (smooth_stable hn hw hq hd hqw (hP k) (hY k) hk).trans hd'
  linarith only [hw', (abs_sub_abs_le_abs_sub _ _).trans hdiff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Report
end
