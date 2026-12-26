module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Pairing
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.Linarith

/-! Weighted Cauchy inequality for the Hessian pairing. The quadratic inequality
also covers vanishing coefficients without division. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

theorem quadratic {b q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hb : b ^ 2 ≤ r * q) (u t : ℝ) :
    2 * t * (b * u) ≤ t ^ 2 * r + q * u ^ 2 := by
  have hs : (2 * t * (b * u)) ^ 2 ≤ (t ^ 2 * r + q * u ^ 2) ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hb (sq_nonneg (2 * t * u))
    linarith [sq_nonneg (t ^ 2 * r - q * u ^ 2)]
  exact le_of_sq_le_sq hs (by positivity)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ψ : (ι → ℝ) → ℝ}

theorem integral_quadratic {B q R : (ι → ℝ) → ℝ}
    (hb : Continuous B) (hq : Continuous q) (hq' : ∀ x, 0 ≤ q x)
    (hR : Integrable R) (hR' : ∀ x, 0 ≤ R x)
    (he : ∀ x, B x ^ 2 ≤ R x * q x) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (i j : ι) (t : ℝ) :
    2 * t * (∫ x, B x * D j (D i ψ) x) ≤
      t ^ 2 * (∫ x, R x) + ∫ x, q x * D j (D i ψ) x ^ 2 := by
  have hi : Integrable fun x => B x * D j (D i ψ) x :=
    (hb.mul (smooth_D (smooth_D hψ i) j).continuous).integrable_of_hasCompactSupport
      (compact_D (compact_D hk i) j).mul_left
  have hj := square_integrable hq hψ hk i j
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hR.const_mul _) hj]
  exact integral_mono (hi.const_mul _) ((hR.const_mul _).add hj) fun x =>
    quadratic (hq' x) (hR' x) (he x) _ _

theorem cauchy {B Q R : ι → ι → (ι → ℝ) → ℝ}
    (hb : ∀ i j, Continuous (B i j)) (hq : ∀ i j, Continuous (Q i j))
    (hq' : ∀ i j x, 0 ≤ Q i j x)
    (hR : ∀ i j, Integrable (R i j)) (hR' : ∀ i j x, 0 ≤ R i j x)
    (he : ∀ i j x, B i j x ^ 2 ≤ R i j x * Q i j x)
    (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    (∑ i, ∑ j, ∫ x, B i j x * D j (D i ψ) x) ^ 2 ≤
      (∑ i, ∑ j, ∫ x, R i j x) * (∑ i, ∑ j, ∫ x, Q i j x * D j (D i ψ) x ^ 2) := by
  let b := ∑ i, ∑ j, ∫ x, B i j x * D j (D i ψ) x
  let q := ∑ i, ∑ j, ∫ x, Q i j x * D j (D i ψ) x ^ 2
  let r := ∑ i, ∑ j, ∫ x, R i j x
  have h (t : ℝ) : 2 * t * b ≤ t ^ 2 * r + q := by
    unfold b q r
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      integral_quadratic (hb i j) (hq i j) (hq' i j) (hR i j) (hR' i j) (he i j) hψ hk i j t
  have hd : discrim r (-2 * b) q ≤ 0 :=
    discrim_le_zero fun t => by linarith [h t]
  unfold discrim at hd
  change b ^ 2 ≤ r * q
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
