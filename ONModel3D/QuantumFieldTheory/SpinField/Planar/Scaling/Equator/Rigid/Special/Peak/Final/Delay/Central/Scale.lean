module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Interpolation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use an intermediate radius polynomial in the curvature. When the spatial
wall is yet smaller the spare eighth of a power pays the entire variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Source.Expansion
open Filter Real Set
open scoped Topology

variable {K A H J t σ r b : ℝ} {u v w : ℝ → ℝ}

variable {N L D : ℝ}

def reach (σ : ℝ) := σ^(-(1/512:ℝ))

theorem reach_large (hs : σ ∈ Ioc (0:ℝ) 1) : 1 ≤ reach σ :=
  one_le_rpow_of_pos_of_le_one_of_nonpos hs.1 hs.2 (by norm_num)

theorem reach_floor (hs : 0 < σ) (hr : 0 < r) (hh : σ ≤ 1/r^512) : r ≤ reach σ := by
  refine le_trans ?_ (rpow_le_rpow_of_nonpos hs hh (by norm_num : -(1/512:ℝ) ≤ 0))
  rw [one_div,inv_rpow (pow_nonneg hr.le 512),← rpow_natCast_mul hr.le]
  norm_num [Real.rpow_neg_one]

theorem reach_tail (hs : σ ∈ Ioc (0:ℝ) 1) : 1/reach σ^4096 ≤ σ := by
  rw [reach,one_div,← rpow_mul_natCast hs.1.le,← rpow_neg hs.1.le]
  exact rpow_le_self_of_le_one hs.1.le hs.2 (by norm_num)

theorem reach_scale (hs : σ ∈ Ioc (0:ℝ) 1) :
    σ * reach σ^5 * σ^(-(1/64:ℝ)) ≤ σ^(15/16:ℝ) := by
  unfold reach
  rw [← rpow_mul_natCast hs.1.le]
  conv_lhs => lhs; lhs; rw [← rpow_one σ]
  rw [← rpow_add hs.1,← rpow_add hs.1]
  exact rpow_le_rpow_of_exponent_ge hs.1 hs.2 (by norm_num)

structure Degree (α N : ℝ) : Prop where
  large : 8 ≤ N
  margin : 64 ≤ N*(α/2)

theorem degree {α : ℝ} (hα : 0 < α) : ∃ N, Degree α N :=
  ⟨max 8 (64/(α/2)),le_max_left ..,(div_le_iff₀ (half_pos hα)).mp (le_max_right ..)⟩

theorem Degree.error {α : ℝ} (hn : Degree α N) (hs : σ ∈ Ioc (0:ℝ) 1) (hb : σ^8 ≤ b) :
    b^(-(10:ℝ)) * (σ^N)^(α/2) ≤ b^(-(4:ℝ))*σ := by
  have hp := hs.1
  have ht : 0 < b := (pow_pos hp _).trans_le hb
  rw [show -(10:ℝ) = -(4:ℝ)+ -(6:ℝ) by norm_num,rpow_add ht,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_right
    (rpow_le_rpow_of_nonpos (pow_pos hp 8) hb (by norm_num : -(6:ℝ) ≤ 0))
    (by positivity : 0 ≤ (σ^N)^(α/2))).trans ?_
  rw [← rpow_natCast_mul hp.le,← rpow_mul hp.le,← rpow_add hp]
  apply rpow_le_self_of_le_one hp.le hs.2
  push_cast
  linarith only [hn.margin]

theorem spare (hs : σ ∈ Ioc (0:ℝ) 1) (hb : 0 < b) (hl : b ≤ σ^8) :
    b^(-(31/8:ℝ)) ≤ σ*b^(-(4:ℝ)) := by
  rw [show -(31/8:ℝ) = (1/8:ℝ) + -(4:ℝ) by norm_num,rpow_add hb]
  refine mul_le_mul_of_nonneg_right ((rpow_le_rpow hb.le hl
    (by norm_num : (0:ℝ) ≤ 1/8)).trans ?_) (by positivity)
  rw [← rpow_natCast_mul hs.1.le]
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
