module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Renew
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The two tree counts have polynomial bounds at the same local
radius. Only the small count enters the binary tree estimate. The
large count will multiply the stretched exponential leaf price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Filter
open Real (exp)
open scoped Topology

variable {R J s b : ℝ} {k m : ℕ}

theorem stretch (hs : 0 < s) (hb : 0 < b) (A : ℝ) (d : ℕ) :
    ∀ᶠ R : ℝ in atTop, A * R^d * exp (-(b*R^s)) ≤ 1 := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d:ℝ)/s) b hb).comp
    (tendsto_rpow_atTop hs)
  have he := ht.const_mul A
  rw [mul_zero] at he
  filter_upwards [he.eventually_le_const zero_lt_one,eventually_gt_atTop 0] with R h hr
  dsimp only [Function.comp_apply] at h
  rw [← Real.rpow_mul hr.le,mul_div_cancel₀ _ hs.ne',Real.rpow_natCast,neg_mul,← mul_assoc] at h
  exact h

namespace Mesh

def coefficient (J : ℝ) := 2*(1 + 5*(2*(3*J*5000)*256^2))

theorem count_bound (hr : 1 ≤ R) (hj : 0 ≤ J) (hk : (k:ℝ) ≤ J*R^3)
    {n a : ℕ} (h : (256:ℝ)^(n+1) ≤ 256^2 * R^a) :
    capacity R k n ≤ (coefficient J)^4 * R^((4+a)*4) := by
  have hp := zero_lt_one.trans_le hr
  have ht : factor R k n ≤ 2*(3*J*5000)*256^2 * R^(4+a) := by
    unfold factor
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (by positivity))
      (by norm_num)) h (by positivity) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  rw [capacity,pow_mul,← mul_pow]
  refine pow_le_pow_left₀ (by unfold factor; positivity) ?_ 4
  unfold coefficient
  linarith only [ht,one_le_pow₀ hr (n := 4+a)]

theorem counts (hr : 1 ≤ R) (hj : 0 ≤ J) (hk : (k:ℝ) ≤ J*R^3)
    (hm : (2:ℝ)^m = R^40) :
    capacity R k 1 ≤ (coefficient J)^4 * R^16 ∧
    capacity R k (2*m) ≤ (coefficient J)^4 * R^2576 := by
  refine ⟨count_bound (a := 0) hr hj hk (by simp),count_bound (a := 640) hr hj hk ?_⟩
  rw [pow_succ,show (256:ℝ)^(2*m) = ((2:ℝ)^m)^16 by
    rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul,← pow_mul]
    congr 1
    omega]
  rw [hm,← pow_mul,show 40*16 = 640 by decide]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg (zero_le_one.trans hr) _)

end Mesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
