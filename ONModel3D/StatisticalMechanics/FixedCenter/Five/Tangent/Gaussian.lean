module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent.Stack
import Mathlib.Tactic

/-! Separate the inverse variance from the Gaussian tail. Truncation is
applied only to the standardized reading error. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent

open Coordinate Linear Real

variable {P p τ σ : ℝ}

theorem square_le_truncated (K t : ℝ) : t ^ 2 ≤ 2 * K ^ 2 + 4 * exp (-K) * exp |t| := by
  rcases le_total |t| K with h | h
  · have ht := sq_le_sq.mpr (h.trans (le_abs_self K))
    exact (ht.trans (by linarith [sq_nonneg K] : K ^ 2 ≤ 2 * K ^ 2)).trans
      (le_add_of_nonneg_right (by positivity))
  have he := Real.pow_div_factorial_le_exp _ (sub_nonneg.mpr h) 2
  norm_num [Nat.factorial] at he
  rw [sub_eq_add_neg, Real.exp_add] at he
  rw [← sq_abs]
  linarith only [he, sq_nonneg (|t| - 2 * K)]

theorem truncated_product_le (K : ℝ) (hp : |p| ≤ P) (t : ℝ) :
    t ^ 2 * p ^ 2 ≤ 2 * K ^ 2 * p ^ 2 + 4 * P ^ 2 * exp (-K) * exp |t| := by
  refine (mul_le_mul_of_nonneg_right (square_le_truncated K t) (sq_nonneg p)).trans ?_
  rw [add_mul]
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hp.trans (le_abs_self _)))
    (by positivity : 0 ≤ 4 * exp (-K) * exp |t|)).trans_eq (by ring)

theorem gaussian_rate_le (x σ S : ℝ) :
    (1 / 2 + S * |x|) / σ ^ 2 ≤ 1 / σ ^ 2 + S ^ 2 * (x / σ) ^ 2 := by
  rw [div_pow, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have h := sq_nonneg (S * |x| - 1)
  have h' := sq_nonneg (S * |x|)
  have he : S ^ 2 * |x| ^ 2 = S ^ 2 * x ^ 2 := by rw [sq_abs]
  linarith only [h, h', he]

theorem baseRate_mul_le (D b d A z K : ℝ) (hτ : 0 < τ) (hσ : τ ≤ σ)
    (hp : |p| ≤ P) :
    baseRate D b d σ A z * p ^ 2 ≤
      ((2 * D ^ 2 + 2 + 2 * K ^ 2) * scale b ^ 2 + 1 / τ ^ 2) * p ^ 2 +
        4 * scale b ^ 2 * P ^ 2 * exp (-K) * exp |(radius b d z - A) / σ| := by
  have hg := gaussian_rate_le (radius b d z - A) σ (scale b)
  have ht := truncated_product_le K hp ((radius b d z - A) / σ)
  have hv := one_div_le_one_div_of_le (pow_pos hτ 2) (pow_le_pow_left₀ hτ.le hσ 2)
  unfold baseRate noiseRate
  linarith only [mul_le_mul_of_nonneg_right hg (sq_nonneg p),
    mul_le_mul_of_nonneg_right hv (sq_nonneg p), mul_le_mul_of_nonneg_left ht (sq_nonneg (scale b))]

variable {V κ : Type} [Fintype V] [Fintype κ]

def square (p : κ × V → ℝ) : ℝ := ∑ c, ∑ i, p (c, i) ^ 2

def noiseMoment (σ : κ → ℝ) (A : κ → V → ℝ) (w : κ × V → ℝ) : ℝ :=
  ∑ c, ∑ i, exp |(w (c, i) - A c i) / σ c|

theorem square_nonneg (p : κ × V → ℝ) : 0 ≤ square p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem noiseMoment_nonneg (σ : κ → ℝ) (A : κ → V → ℝ) (w : κ × V → ℝ) :
    0 ≤ noiseMoment σ A w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le

theorem baseError_le (D b : ℝ) (d : V → ℝ) {σ : κ → ℝ} (A : κ → V → ℝ)
    (z : κ × V → ℝ) {p : κ × V → ℝ} (K : ℝ) (hτ : 0 < τ) (hσ : ∀ c, τ ≤ σ c)
    (hp : ∀ c i, |p (c, i)| ≤ P) :
    baseError D b d σ A z p ≤
      ((2 * D ^ 2 + 2 + 2 * K ^ 2) * scale b ^ 2 + 1 / τ ^ 2) * square p +
        4 * scale b ^ 2 * P ^ 2 * exp (-K) *
          noiseMoment σ A (decode b (fun c : κ × V => d c.2) z) := by
  simp only [baseError, copyError, square, noiseMoment, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun i _ =>
    baseRate_mul_le _ _ _ _ _ K hτ (hσ c) (hp c i)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Tangent
