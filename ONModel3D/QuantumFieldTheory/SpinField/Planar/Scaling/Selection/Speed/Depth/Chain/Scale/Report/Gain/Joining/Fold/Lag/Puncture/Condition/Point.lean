module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Factor
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A determinant controls the signed discrepancy on the joint mass. The change of the real mass is paid under both couplings, where the relevant marginals agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {a b R : ℝ} {d : Direction}

def gap (a b : ℝ) (x d u v : Direction) :=
  C a * x - C b * (u*v*d⁻¹)

private theorem resolve (hd : coeff 0 d = 1) (a b : ℝ) (x u v z : Direction) :
    gap a b x d u v * z =
      C a * ((x*d-u*v) * (d⁻¹*z)) + C (a-b) * ((u*v) * (d⁻¹*z)) := by
  have hm : d*d⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [← coeff_zero_eq_constantCoeff_apply,hd]; exact one_ne_zero)
  rw [gap,map_sub]
  calc
    _ = C a * x * (d*d⁻¹) * z - C b * (u*v*d⁻¹)*z := by rw [hm,mul_one,sub_mul]
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem point (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 < R)
    (hd : coeff 0 d = 1) (k : ℕ) (x u v e f g : Direction) :
    testNorm k 1 (gap a b x d u v * (e*f*g)) ≤
      R * (a * testNorm k 1 (x*d-u*v)^2 + |a-b|) +
      (R⁻¹ * (2 * (k+1:ℝ)^2)) * ((a+b) * reserve k d u v e f g) := by
  let z := scale k d u v e f g
  let r := testNorm k 1 (x*d-u*v)
  obtain ⟨hs,ht⟩ := scale_bound k d u v e f g hd
  have hz : 0 ≤ z := (apply_nonneg ..).trans hs
  have hr : 0 ≤ r := apply_nonneg ..
  have h₀ : testNorm k 1 (gap a b x d u v * (e*f*g)) ≤
      a * (r*z) + |a-b| * z := by
    rw [resolve hd]
    refine (map_add_le_add ..).trans (add_le_add ?_
      ((scaled ..).trans (mul_le_mul_of_nonneg_left ht (abs_nonneg _))))
    refine (scaled ..).trans ?_
    rw [abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left ((map_mul_le_mul ..).trans
      (mul_le_mul_of_nonneg_left hs hr)) ha
  have h₁ : a * (r*z) ≤ a * (R⁻¹*z^2 + R*r^2) := by
    refine mul_le_mul_of_nonneg_left ?_ ha
    linarith only [weighted_square hR z r,mul_nonneg hr hz]
  have h₂ := mass_square hR ha hb z
  have h₃ := mul_le_mul_of_nonneg_left (scale_squared k d u v e f g)
    (show 0 ≤ R⁻¹ * (2*(a+b)) by positivity)
  have h₄ : 0 ≤ R⁻¹ * b * z^2 := by positivity
  change _ ≤ R * (a * r^2 + |a-b|) + _
  change R⁻¹ * (2*(a+b)) * z^2 ≤ _ at h₃
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem determinant_square (k : ℕ) (x : Direction) :
    testNorm k 1 x ^ 2 ≤ (k+1:ℝ) * ∑ i ∈ range (k+1), |coeff i x|^2 := by
  rw [Screen.norm_sum]
  simpa only [card_range,Nat.cast_succ] using
    (sq_sum_le_card_mul_sum_sq (s := range (k+1)) (f := fun i => |coeff i x|))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Condition
end
