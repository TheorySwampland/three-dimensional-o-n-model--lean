module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Piece
import Mathlib.Tactic.Positivity

/-! Compare the local moments with the two radius regimes in the budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Real MeasureTheory Set

theorem power_div {d : ℝ} (hd : 0 < d) (ℓ : ℝ) :
    d ^ (-1-ℓ) = d⁻¹ * d ^ (-ℓ) := by
  rw [sub_eq_add_neg, rpow_add hd, rpow_neg_one]

theorem scale_large {ℓ r d M B s a b e : ℝ} (hl : 1 < ℓ) (hr : 0 < r) (hr' : r ≤ 1)
    (hd : r ≤ d) (hm : 0 ≤ M) (hu : B ≤ M)
    (h0 : 0 ≤ s) (h1 : s ≤ 1) (ha : 0 ≤ a) (ht : 0 ≤ b) (he : 0 ≤ e) :
    2*s * (M * d ^ (-ℓ) * (a/d + b + 2*e)) + 2 * (B * b / d) ≤
      4*M * (s * (d ^ (-1-ℓ) * a) + r ^ (-ℓ) * (b + e)) := by
  have hp := hr.trans_le hd
  have hx := rpow_le_rpow_of_nonpos hr hd (neg_nonpos.mpr (zero_le_one.trans hl.le))
  have h2 := (mul_le_of_le_one_left (by positivity : 0 ≤ d ^ (-ℓ)) h1).trans hx
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ M * (b+2*e) by positivity)
  have h4 := mul_le_mul (mul_le_mul_of_nonneg_right hu ht) (inverse_tail hl hr hr' hd)
    (by positivity) (by positivity)
  rw [power_div hp, div_eq_mul_inv, div_eq_mul_inv]
  linarith only [h3, h4, show 0 ≤ M * s * d⁻¹ * d ^ (-ℓ) * a by positivity]

theorem scale_small {C M B s v d e : ℝ} (hc : 0 ≤ C) (hcm : C ≤ M)
    (hb : B ≤ M) (hs : s ≤ 1) (hv : 0 ≤ v) (hd : 0 < d) (he : 0 ≤ e) :
    2*s*C + 2*(B*v/d) ≤ 4*M * (1 + v/d + e) := by
  rw [mul_div_assoc]
  have hm := hc.trans hcm
  have hu := mul_le_mul_of_nonneg_right hb (div_nonneg hv hd.le)
  linarith only [hu, mul_le_mul_of_nonneg_right hs hc, hcm, hm,
    mul_nonneg hm he, mul_nonneg hm (div_nonneg hv hd.le)]

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {k : ℝ}

theorem price_mean (hk : 1 ≤ k) (i : V) :
    (∫ x, G.price k x i ∂G.μ) ≤ 4 * (G.C * poly G.K) * G.payment k i := by
  have hi := G.integrable (G.piece_cont i)
  have hj := G.integrable (G.lost_cont i)
  have hv := G.visits_nonneg i
  have ht := G.tail_nonneg i
  have hr := G.hr
  have hp := one_pos.trans_le hk
  have ha := G.removed_mean i
  have hn : 0 ≤ 2 * k ^ (1-G.ℓ) := by positivity
  have hw := power_weight G.hl hk
  unfold price
  rw [integral_add (hi.const_mul _) (hj.const_mul _), integral_const_mul, integral_const_mul]
  rcases le_or_gt G.r (G.d i) with h | h
  · rw [ite_eq_left h] at ha
    rw [payment, ite_eq_left h]
    exact (add_le_add (mul_le_mul_of_nonneg_left (G.piece_large i h) hn)
      (mul_le_mul_of_nonneg_left ha zero_le_two)).trans
      (scale_large G.hl G.hr G.hr' h (G.bound.total_pos _).le (G.bound.tail_le _)
        (by positivity) hw (G.delta_nonneg _) ht (exp_pos _).le)
  · rw [ite_eq_right (not_le.mpr h)] at ha
    rw [G.piece_small i h, payment, ite_eq_right (not_le.mpr h)]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha zero_le_two)).trans
      (scale_small G.bound.pos.le (le_mul_of_one_le_right G.bound.pos.le (poly_ge _))
        (G.bound.tail_le _) hw hv (G.box.pos _) (by positivity))

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
