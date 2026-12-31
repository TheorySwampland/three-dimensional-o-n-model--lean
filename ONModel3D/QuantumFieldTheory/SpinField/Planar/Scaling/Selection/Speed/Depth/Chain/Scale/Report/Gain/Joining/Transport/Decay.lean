module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Growth
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section

/-! Trade half of the late spatial decay for a small time error and bound the loss on the initial boxes. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)

variable {b d c C W : ℝ} {r i : ℕ}

theorem late_decay (hb : 1 < b) (hd : 0 < d) (hW : 0 ≤ W)
    (h : 32*log b ≤ d/2*W) (hr : radius W i ≤ r) :
    level b i * exp (-(d*r)) ≤ rate b 12 i * exp (-(d/2*r)) := by
  have hb' := zero_lt_one.trans hb
  have he : exp (-(d/2*r)) ≤ rate b 32 i :=
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr)
      (half_pos hd).le))).trans (exp_radius hb' (half_pos hd) hW (m := 32) (by norm_num; exact h) i)
  have h₁ := (mul_le_mul_of_nonneg_left he (level_pos hb' i).le).trans
    (gain_rate hb.le (by decide : 20+12 ≤ 32) i)
  rw [show -(d*r) = -(d/2*r) + -(d/2*r) by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem early_decay (hb : 1 < b) (hc : 0 < c) (hW : 0 ≤ W)
    (h : c*(W+1) ≤ log b) (hr : r ≤ radius W i) :
    rate b 12 i ≤ b*rate b 2 i * exp (-(c*r)) := by
  have hb' := zero_lt_one.trans hb
  have hi := Precision.radius_le hW hr
  have he : exp (c*r) ≤ b*b^i := by
    have hu : c*r ≤ log b + i*log b := by
      linarith only [mul_le_mul_of_nonneg_left hi hc.le,
        mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+(i:ℝ))]
    exact (Real.exp_le_exp.mpr hu).trans_eq (by
      rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log hb'])
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
  have ht : b^i * rate b 12 i ≤ rate b 2 i := by
    simpa only [pow_one] using gain_rate hb.le (by decide : 1+2 ≤ 12) i
  refine (mul_le_mul_of_nonneg_left he (rate_pos hb' _ _).le).trans ?_
  rw [mul_left_comm,mul_comm (rate b 12 i)]
  exact mul_le_mul_of_nonneg_left ht hb'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end

/-! A larger moving observation contains both successive columns and pays for every row of the terminal channel. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport

open Real (exp log)
variable {b D W H T : ℝ} {M k : ℕ}

theorem room (hD : 0 ≤ D) (hW : 2*D+40 ≤ W) (i : ℕ) :
    2*radius D i+32 ≤ radius W i ∧ radius D (i+1) ≤ radius W i := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  have hx := mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ 1+(i:ℝ))
  have hy := radius_lower W i
  have hz := mul_nonneg hD hi
  have h₁ := Precision.radius_le (i := i) hD (le_refl (radius D i))
  have h₂ := Precision.radius_le (i := i+1) hD (le_refl (radius D (i+1)))
  rw [Nat.cast_add,Nat.cast_one] at h₂
  constructor
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
    linarith only [h₁,hx,hy,hD,hz,hi]
  · apply (Nat.cast_le (α := ℝ)).mp
    linarith only [h₂,hx,hy,hD,hz,hi]

theorem radius_succ (hW : 0 ≤ W) (i : ℕ) : radius W i ≤ radius W (i+1) := by
  apply Nat.ceil_mono
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_succ i))) hW

theorem joint_rate (hb : 1 < b) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hm : 32*k+1 ≤ M) (hk : 0 < k) (i : ℕ)
    (h : ((box (radius W i)).card : ℝ)*b⁻¹^i ≤ T) :
    H*rate b M i+(box (radius W i)).card*(H*rate b M i) ≤
      ((1+H*(1+T))*rate b 32 i)^k := by
  have hb' := zero_lt_one.trans hb
  have he := rate_le hb.le (show 32*k ≤ M by omega) i
  have hu : rate b (32*k+1) i = b⁻¹^i*rate b (32*k) i := by
    rw [rate,pow_succ,mul_inv_rev,mul_pow]
    rfl
  have ht : ((box (radius W i)).card:ℝ)*rate b M i ≤ T*rate b (32*k) i := by
    refine (mul_le_mul_of_nonneg_left (rate_le hb.le hm i) (Nat.cast_nonneg _)).trans ?_
    rw [hu,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (rate_pos hb' _ _).le
  refine le_trans ?_ (rate_root hb.le (by positivity : 0 ≤ H*(1+T)) hk le_rfl i)
  linarith only [mul_le_mul_of_nonneg_left he hH,mul_le_mul_of_nonneg_left ht hH]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport
end
