module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Index.Definition
public import UniqueCFT.Geometry.Crown.SweepScale
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Power bounds for the retained resolution

Rounding the side count costs a factor of at most two. The reciprocal
half opening therefore grows at most as the inverse forty-eighth power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Index

open Real Set

variable {Q w p ε : ℝ} {n : ℕ}

theorem large (hQ : 1000 ≤ Q) (hw : w ∈ Ioc (0:ℝ) 1) :
    Q ≤ (sides Q w : ℝ) ∧ (sides Q w : ℝ) ≤ 2*Q*w^(-8:ℝ) ∧
      (sides Q w : ℝ)^(7/8:ℝ) ≤ (sides Q w : ℝ)*w ∧ 1000 ≤ (sides Q w : ℝ)*w := by
  have h₁ : 1 ≤ Q := by linarith
  have hu : 1 ≤ w^(-8:ℝ) := by
    simpa using rpow_le_rpow_of_exponent_ge hw.1 hw.2 (by norm_num : (-8:ℝ) ≤ 0)
  have hq := le_mul_of_one_le_right (zero_le_one.trans h₁) hu
  have hs : Q*w^(-8:ℝ) ≤ (sides Q w : ℝ) := Nat.le_ceil _
  have hn := hq.trans hs
  have hp := lt_of_lt_of_le zero_lt_one (h₁.trans hn)
  refine ⟨hn,?_,?_,?_⟩
  · rw [mul_assoc,two_mul]
    exact (Nat.ceil_lt_add_one (zero_le_one.trans (h₁.trans hq))).le.trans
      (add_le_add_right (h₁.trans hq) _)
  · rw [show (7/8:ℝ) = 1 + -(1/8:ℝ) by norm_num,rpow_add hp,rpow_one]
    have hl := (le_mul_of_one_le_left (rpow_nonneg hw.1.le (-8)) h₁).trans hs
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    refine (rpow_le_rpow_of_nonpos (rpow_pos_of_pos hw.1 _) hl (by norm_num : -(1/8:ℝ) ≤ 0)).trans_eq ?_
    rw [← rpow_mul hw.1.le,show (-8:ℝ) * -(1/8) = 1 by norm_num,rpow_one]
  · have hv : 1 ≤ w^(-8:ℝ)*w := by
      rw [← rpow_add_one hw.1.ne']
      simpa using rpow_le_rpow_of_exponent_ge hw.1 hw.2 (by norm_num : (-8:ℝ)+1 ≤ 0)
    exact hQ.trans ((le_mul_of_one_le_right (zero_le_one.trans h₁) hv).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hw.1.le))

theorem cut (hn : 256 ≤ n) : opening n ∈ Ioc 0 (UniqueCFT.Geometry.Crown.cut n) ∧
    opening n / 2 ∈ Ioc (0:ℝ) 1 := by
  have h₂ : (2:ℝ) ≤ n := by linarith only [UniqueCFT.Geometry.Crown.cast_large hn]
  have hp := lt_of_lt_of_le zero_lt_two h₂
  have h₁ := one_le_two.trans h₂
  have ha : 0 < opening n := rpow_pos_of_pos hp _
  refine ⟨⟨ha,?_⟩,half_pos ha,(half_le_self ha.le).trans ?_⟩
  · rw [UniqueCFT.Geometry.Crown.cut,le_div_iff₀ hp,opening,← rpow_add_one hp.ne']
    refine (rpow_le_rpow_of_exponent_le h₁ (by norm_num : (-6:ℝ)+1 ≤ -1)).trans ?_
    rw [rpow_neg_one]
    rw [← one_div]
    exact (one_div_le_one_div_of_le zero_lt_two h₂).trans (by linarith only [pi_gt_three])
  · exact rpow_le_one_of_one_le_of_nonpos h₁ (by norm_num)

theorem small (hQ : 1000 ≤ Q) (hw : w ∈ Ioc (0:ℝ) 1) :
    (sides Q w : ℝ)^(-(1/2):ℝ) ≤ Q^(-(1/2):ℝ)*w^4 := by
  have hq : 0 < Q := by linarith
  have hs : Q*w^(-8:ℝ) ≤ (sides Q w : ℝ) := Nat.le_ceil _
  refine (rpow_le_rpow_of_nonpos (mul_pos hq (rpow_pos_of_pos hw.1 _)) hs
    (by norm_num : -(1/2:ℝ) ≤ 0)).trans_eq ?_
  rw [mul_rpow hq.le (rpow_nonneg hw.1.le _),← rpow_mul hw.1.le,
    show (-8:ℝ) * -(1/2) = (4:ℕ) by norm_num,rpow_natCast]

private theorem reciprocal (hQ : 1000 ≤ Q) (hw : w ∈ Ioc (0:ℝ) 1) :
    (opening (sides Q w)/2)⁻¹ ≤ (2*(2*Q)^6)*w^(-48:ℝ) := by
  have hq : 0 < Q := by linarith
  have hs := (large hQ hw).2.1
  rw [opening,inv_div,div_eq_mul_inv,rpow_neg (Nat.cast_nonneg _),inv_inv,
    show (6:ℝ) = (↑(6:ℕ):ℝ) by norm_num,rpow_natCast]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 6)
    zero_le_two).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast hw.1.le,← mul_assoc,show (-8:ℝ)*(↑(6:ℕ):ℝ) = -48 by norm_num]

theorem angular (hQ : 1000 ≤ Q) (hw : w ∈ Ioc (0:ℝ) 1) (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    (opening (sides Q w)/2)^(-p) ≤ (2*(2*Q)^6)*w^(-(1/4):ℝ) := by
  have hq : 1 ≤ 2*Q := by linarith
  have hc : 1 ≤ 2*(2*Q)^6 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hq)
  have hz := Nat.cast_nonneg (α := ℝ) (sides Q w)
  have hθ : 0 ≤ opening (sides Q w)/2 := div_nonneg (rpow_nonneg hz _) zero_le_two
  rw [rpow_neg hθ,← inv_rpow hθ]
  refine (rpow_le_rpow (inv_nonneg.mpr hθ) (reciprocal hQ hw) hp.1.le).trans ?_
  rw [mul_rpow (zero_le_one.trans hc) (rpow_nonneg hw.1.le _),← rpow_mul hw.1.le]
  refine mul_le_mul ?_ (rpow_le_rpow_of_exponent_ge hw.1 hw.2 ?_)
    (rpow_nonneg hw.1.le _) (zero_le_one.trans hc)
  · simpa using rpow_le_rpow_of_exponent_le hc (hp.2.trans (by norm_num : (1:ℝ)/384 ≤ 1))
  · linarith only [hp.2]

theorem discard (hQ : 1000 ≤ Q) (he : ε ∈ Ioc (0:ℝ) 1) :
    ε/(opening (sides Q (ε^(1/50:ℝ)))/2) ≤ (2*(2*Q)^6)*ε^(3/200:ℝ) := by
  have hw : ε^(1/50:ℝ) ∈ Ioc (0:ℝ) 1 :=
    ⟨rpow_pos_of_pos he.1 _,rpow_le_one he.1.le he.2 (by norm_num)⟩
  rw [div_eq_mul_inv,mul_comm]
  refine (mul_le_mul_of_nonneg_right (reciprocal hQ hw) he.1.le).trans ?_
  rw [← rpow_mul he.1.le,mul_assoc,← rpow_add_one he.1.ne']
  have hq : 0 < Q := by linarith
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge he.1 he.2
    (by norm_num)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained.Index
end
