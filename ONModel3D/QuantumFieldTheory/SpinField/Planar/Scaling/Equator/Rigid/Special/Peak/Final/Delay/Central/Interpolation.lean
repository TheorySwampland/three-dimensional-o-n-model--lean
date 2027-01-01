module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Modulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A normalized approximation controls the change of the true reading.
Only the initial mass needs a lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Source.Expansion
open Filter Real Set
open scoped Topology

variable {K A H J t σ r b : ℝ} {u v w : ℝ → ℝ}

structure Comparison (σ J H K : ℝ) (u v w : ℝ → ℝ) : Prop where
  active : σ ∈ Ioc (0:ℝ) 1
  cost : 0 ≤ J
  size : 1 ≤ K
  bound : ∀ t : ℝ, |t| ≤ 1/2 → |u t| ≤ J
  ratio : Series 2 w
  lower : 1 ≤ K*w 0
  upper : ∀ t : ℝ, |t| ≤ 1/2 → |w t| ≤ 1
  error : ∀ t : ℝ, |t| ≤ 1/2 → |u t*w t^2-v t| ≤ J*σ
  series : Series (J*σ^(-H)) v

namespace Comparison

variable (h : Comparison σ J H K u v w)
include h

theorem approx (t : ℝ) (ht : |t| ≤ 1/2) : |v t| ≤ 2*J := by
  have he := h.error t ht
  rw [abs_sub_comm] at he
  have hh := abs_add_le (v t-u t*w t^2) (u t*w t^2)
  rw [sub_add_cancel,abs_mul,abs_pow] at hh
  have hu := (mul_le_of_le_one_right (abs_nonneg (u t))
    (pow_le_one₀ (abs_nonneg _) (h.upper t ht) (n := 2))).trans (h.bound t ht)
  linarith only [hh,he,hu,mul_le_of_le_one_right h.cost h.active.2]

theorem normalize (ht : |t| ≤ 1/2) :
    |u t-u 0| ≤ K^2 * (2*J*σ + |v t-v 0| + 16*J*|t|) := by
  have hi : |w t^2-w 0^2| ≤ 16*|t| := by
    rw [sq_sub_sq,abs_mul]
    have hm := (abs_add_le ..).trans (add_le_add (h.upper t ht) (h.upper 0 (by norm_num)))
    have hw := h.ratio.taylor.change ht
    exact (mul_le_mul hm hw (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have he : |(u t-u 0)*w 0^2| ≤ 2*J*σ + |v t-v 0| + 16*J*|t| := by
    rw [show (u t-u 0)*w 0^2 = ((u t*w t^2-v t)-(u 0*w 0^2-v 0)) +
      (v t-v 0) - u t*(w t^2-w 0^2) by ring]
    refine (abs_sub ..).trans ?_
    rw [abs_mul]
    exact (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_sub ..).trans
      (add_le_add (h.error t ht) (h.error 0 (by norm_num)))) le_rfl))
      (mul_le_mul (h.bound t ht) hi (abs_nonneg _) h.cost)).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [abs_mul,abs_of_nonneg (sq_nonneg (w 0)),mul_left_comm,← mul_pow]
  exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h.lower)

theorem price (ha : Modulus H A) (ht : |t| ≤ 1/2) :
    |u t-u 0| ≤ K^2 * (2*J*σ + (A+16)*J*σ^(-(1/64:ℝ))*|t|) := by
  have hp := ha h.active h.cost h.series h.approx t ht
  have hh := one_le_rpow_of_pos_of_le_one_of_nonpos h.active.1 h.active.2
    (by norm_num : -(1/64:ℝ) ≤ 0)
  have hl := le_mul_of_one_le_right (mul_nonneg h.cost (abs_nonneg t)) hh
  exact (h.normalize ht).trans (mul_le_mul_of_nonneg_left
    (by linarith only [hp,hl]) (sq_nonneg _))

end Comparison

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
