module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Doubling

/-!
# The finite comparison and the initial fixed templates

These are the two estimates used in the doubling argument. In the comparison,
the coefficient of the antipodal reading is uniform as the error tends to zero.
The starting estimate first fixes a large scale ratio, then takes the width to
infinity. It permits a new lower threshold for each such ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The two bounds over each interval `[n,2n]`, using a common support radius. -/
def BoxComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (ε C e : ℝ) (r t : ℕ) : Prop :=
  ∀ n, t ≤ n → ∀ X, Admissible c X → DependsOn X (box r : Set Site) →
    ∀ M, PredictionBound ε r n X M →
      ∀ k, n ≤ k → k ≤ 2 * n →
        |antipodal ν Δ c X k - antipodal ν Δ c X n| ≤ e * M ∧
        (k : ℝ) ^ 3 * prediction X k ≤ C * |antipodal ν Δ c X n| + e * M

/-- The finite-box comparison of the spin-two gap, uniform in the observable
and the support radius. The modulus is expressed by its epsilon thresholds. -/
def FiniteComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (ε C : ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ K : ℕ, 0 < K ∧ ∀ r : ℕ, 0 < r →
    BoxComparison ν Δ c ε C e r (K * r)

/-- Uniform starting bounds and the antipodal response of a six-pair template.
Only arbitrarily large fixed scale ratios are needed. -/
def TemplateStart (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (c : Part) (ε M : ℝ) : Prop :=
  ∀ d : ℝ, 0 < d → ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∀ᶠ R : ℕ+ in atTop,
    let U := template Δ B z R (polarization c)
    let r := 16 * R.val
    PredictionBound ε r (K * r) U M ∧ |antipodal ν Δ c U (K * r) - 1| ≤ d

/-- The scale-uniform elimination estimate retains the initial support radius.
The loss in the coefficient can be made arbitrarily small independently of
the constant in the prediction estimate. -/
def MovingComparison (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (c : Part) (ε η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ d : ℝ, 0 < d → ∃ K : ℕ, 0 < K ∧
    ∀ r : ℕ, (D.base c).val ≤ r → ∀ t, K * r ≤ t →
      ∀ X, Admissible c X → DependsOn X (box r : Set Site) →
        ∀ M, PredictionBound ε r t X M →
          |D.coefficient c X * D.factor c t - antipodal ν Δ c X t| ≤ d * M ∧
          ∀ n, t ≤ n →
            PredictionBound ε r n
              (X - D.coefficient c X • template Δ B z (D.base c) (polarization c))
              (C * ((t : ℝ) / n) ^ η * M)

theorem BoxComparison.later {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Δ : ℝ} {c : Part} {ε C e : ℝ} {r t t' : ℕ}
    (h : BoxComparison ν Δ c ε C e r t) (hle : t ≤ t') :
    BoxComparison ν Δ c ε C e r t' :=
  fun n hn => h n (hle.trans hn)

namespace Calibration

/-- A choice of numerical margins used at each doubling.
The exponent of the retained saving is `ε / 2`. -/
structure Tolerance (ε C H θ e : ℝ) : Prop where
  exponent : 0 < ε
  large : 1 ≤ H
  coefficient : 4 * C ≤ H
  pos : 0 < θ
  quarter : θ ≤ 1 / 4
  contraction : (1 / 2 : ℝ) ^ ε + θ ≤ (1 / 2 : ℝ) ^ (ε / 2)
  margin : (1 / 2 : ℝ) ^ (ε / 2) + 2 * θ ≤ 1
  error : 0 < e
  small : e * (2 * H + 1) ≤ θ

namespace Tolerance

variable {ε C H θ e : ℝ}

theorem exists_margin (hε : 0 < ε) (C M : ℝ) :
    ∃ H θ e, 2 * M ≤ H ∧ Tolerance ε C H θ e := by
  let H := max (max 1 (4 * C)) (2 * M)
  have hH : 1 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  let a := (1 / 2 : ℝ) ^ ε
  let q := (1 / 2 : ℝ) ^ (ε / 2)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (half_pos hε)
  have haq : a < q := Real.rpow_lt_rpow_of_exponent_gt
    (by norm_num) (by norm_num) (half_lt_self hε)
  let θ := min (1 / 4 : ℝ) (min (q - a) ((1 - q) / 2))
  have hθ : 0 < θ := lt_min (by norm_num)
    (lt_min (sub_pos.mpr haq) (half_pos (sub_pos.mpr hq)))
  have hθ₁ : θ ≤ q - a := (min_le_right _ _).trans (min_le_left _ _)
  have hθ₂ : θ ≤ (1 - q) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hden : 0 < 2 * H + 1 := by linarith
  exact ⟨H, θ, θ / (2 * H + 1), le_max_right _ _, hε, hH,
    (le_max_right _ _).trans (le_max_left _ _), hθ, min_le_left _ _,
    show a + θ ≤ q by linarith, show q + 2 * θ ≤ 1 by linarith,
    div_pos hθ hden, (div_mul_cancel₀ _ hden.ne').le⟩

theorem shrink {d : ℝ} (h : Tolerance ε C H θ e) (hd : 0 < d) (hle : d ≤ e) :
    Tolerance ε C H θ d := by
  refine { h with error := hd, small := ?_ }
  exact (mul_le_mul_of_nonneg_right hle (by linarith [h.large])).trans h.small

theorem height (h : Tolerance ε C H θ e) : 0 < H :=
  one_pos.trans_le h.large

theorem error_le (h : Tolerance ε C H θ e) : e ≤ θ :=
  (le_mul_of_one_le_right h.error.le (by linarith [h.large])).trans h.small

theorem error_double (h : Tolerance ε C H θ e) : e * (2 * H) ≤ θ :=
  (mul_le_mul_of_nonneg_left (by linarith) h.error.le).trans h.small

theorem error_height (h : Tolerance ε C H θ e) : e * H ≤ θ :=
  (mul_le_mul_of_nonneg_left (by linarith [h.large]) h.error.le).trans h.small

theorem half (h : Tolerance ε C H θ e) : C + e * H ≤ H / 2 := by
  linarith [h.coefficient, h.error_height, h.large, h.quarter]

theorem attenuation (h : Tolerance ε C H θ e) : (1 / 2 : ℝ) ^ ε ≤ 1 - θ := by
  linarith [h.contraction, h.margin, h.pos]

theorem ratio_le_one (h : Tolerance ε C H θ e) : e / θ ≤ 1 :=
  (div_le_one h.pos).2 h.error_le

theorem ratio_height (h : Tolerance ε C H θ e) : e / θ * (2 * H) ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one h.pos]
  exact h.error_double

end Tolerance
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
