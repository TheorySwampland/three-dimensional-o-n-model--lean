module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup

/-! Multiplying adjacent four-point scales cancels the intermediate
width ratios. Each intermediate shell contributes two propagators. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Estimate

variable {H p s t q : ℝ}

theorem fee_pos (Δ α : ℝ) (hp : 0 < p) (hs : 0 < s) : 0 < fee Δ α p s := by
  unfold fee green
  positivity

theorem fee_mul (Δ α : ℝ) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) :
    fee Δ α p s * fee Δ α s t = fee Δ α p t * (green Δ s)^2 := by
  unfold fee
  rw [mul_mul_mul_comm, ← Real.mul_rpow (div_pos hp hs).le (div_pos hs ht).le,
    div_mul_div_cancel₀ hs.ne']
  ac_rfl

theorem fees (Δ α : ℝ) (hp : 0 < p) (hs : 0 < s) (ht : 0 < t) (hq : 0 < q) :
    fee Δ α p s * fee Δ α s t * fee Δ α t q =
      fee Δ α p q * (green Δ s)^2 * (green Δ t)^2 := by
  rw [fee_mul Δ α hp hs ht, mul_right_comm, fee_mul Δ α hp ht hq, mul_right_comm]

theorem cut_green (Δ : ℝ) (hH : 1 ≤ H) (hs : 0 < s) :
    green Δ (cut H s) = (2*H)^(2*Δ) * green Δ s := by
  unfold green cut
  rw [Real.div_rpow hs.le (by positivity), neg_mul, Real.rpow_neg (by positivity : 0 ≤ 2*H),
    div_inv_eq_mul, mul_comm]

theorem cap_div (Δ : ℝ) (hH : 1 ≤ H) (hs : 0 < s) (ht : 0 < t) :
    cap Δ (cut H t) / cap Δ (cut H s) = (s/t)^(2*Δ) := by
  rw [cap, cap, cut_green Δ hH ht, cut_green Δ hH hs, mul_div_mul_left _ _ two_ne_zero,
    mul_div_mul_left _ _ (by positivity), green, green, neg_mul,
    Real.rpow_neg ht.le, Real.rpow_neg hs.le, inv_div_inv, Real.div_rpow hs.le ht.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
