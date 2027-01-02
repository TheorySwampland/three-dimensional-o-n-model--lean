module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Multiply analytic readings using the ordinary scalar Cauchy product, independently of the dimension of a truncated jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate

open Finset Filter Network Network.Flow
open Shield.Frontier.Letter.Activation.Record
open Residue (Expands coeffApply)
open scoped Classical Topology

variable {f g : ℝ → ℝ} {K L C B : ℝ}

structure Budget (f : ℝ → ℝ) (K C : ℝ) : Prop where
  analytic : AnalyticAt ℝ f 0
  rate : 0 ≤ K
  charge : 0 ≤ C
  bound : ∀ n, |Arc.coeff 0 f n| ≤ K^n * C

namespace Budget

theorem mono (h : Budget f K C) (hr : K ≤ L) (hc : C ≤ B) :
    Budget f L B :=
  ⟨h.analytic,h.rate.trans hr,h.charge.trans hc,fun n =>
    (h.bound n).trans (mul_le_mul (pow_le_pow_left₀ h.rate hr _) hc h.charge
      (pow_nonneg (h.rate.trans hr) _))⟩

theorem const_mul (h : Budget f K C) (a : ℝ) :
    Budget (fun t => a * f t) K (|a| * C) := by
  refine ⟨analyticAt_const.mul h.analytic,h.rate,mul_nonneg (abs_nonneg _) h.charge,fun j => ?_⟩
  rw [ray_mul h.analytic (C := a) .rfl,abs_mul,mul_left_comm (K^j)]
  exact mul_le_mul_of_nonneg_left (h.bound j) (abs_nonneg _)

theorem mul (h : Budget f K C) (h' : Budget g L B) :
    Budget (fun t => f t * g t) (2 * max K L) (C * B) := by
  have hp : 0 ≤ max K L := h.rate.trans (le_max_left ..)
  have hq := mul_nonneg h.charge h'.charge
  refine ⟨h.analytic.mul h'.analytic,mul_nonneg zero_le_two hp,hq,fun n => ?_⟩
  have hx := ((Arc.expands h.analytic).map (ContinuousLinearMap.lsmul ℝ ℝ)).apply
    (Arc.expands h'.analytic)
  have he := (Arc.expands (h.analytic.mul h'.analytic)).unique hx .rfl
  change Arc.coeff 0 (fun t => f t * g t) = _ at he
  rw [he,coeffApply,mul_pow]
  refine (abs_sum_le_sum_abs ..).trans
    ((sum_le_card_nsmul _ _ ((max K L)^n * (C*B)) (fun i hi => ?_)).trans ?_)
  · have ht := Nat.le_of_lt_succ (mem_range.mp hi)
    change |Arc.coeff 0 f i * Arc.coeff 0 g (n-i)| ≤ _
    rw [abs_mul]
    refine (mul_le_mul ((h.mono (le_max_left K L) le_rfl).bound i)
      ((h'.mono (le_max_right K L) le_rfl).bound (n-i)) (abs_nonneg _)
      (mul_nonneg (pow_nonneg hp _) h.charge)).trans_eq ?_
    rw [mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le ht]
  rw [card_range,nsmul_eq_mul,mul_assoc (2^n)]
  exact mul_le_mul_of_nonneg_right (Start.geometric_count _) (mul_nonneg (pow_nonneg hp _) hq)

end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Estimate
end
