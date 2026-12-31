module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fixed wall the power loss caused by the running
exponent is uniformly bounded. The only counterterm entering
the bound is evaluated at the fixed outer hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open Equator.Quiet.Profile.Insertion
open Critical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {B C K H σ d a r x m c e : ℝ}

def wall (d : ℝ) := d^(-(4:ℝ)) + 1

def fullCost (P : Pricing ν B) (T : Rate ν) (C K H σ d m : ℝ) :=
  |Short.scalar P T C + Short.fee P T C K H σ| * wall d +
    |B * P.magnetic| * m * d^(-(3/4:ℝ))

def diffCost (P : Pricing ν B) (T : Rate ν) (C K H σ d : ℝ) :=
  |Short.fee P T C K H σ| * wall d

theorem wall_le (hd : d ∈ Ioc (0:ℝ) 1) (ha : 0 < a)
    (he : e ≤ 4) (hx : exp (-(x/8)) ≤ a) (W : ℝ) :
    |a⁻¹| * (W * (a*d^(-e) + exp (-(x/8)))) ≤ |W| * wall d := by
  have hp := hd.1
  have hw : (a*d^(-e) + exp (-(x/8))) ≤ a*wall d := by
    rw [wall,mul_add,mul_one]
    exact add_le_add (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hp hd.2 (neg_le_neg he)) ha.le) hx
  rw [abs_of_pos (inv_pos.mpr ha)]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul (le_abs_self W) hw (by positivity) (abs_nonneg W))
    (inv_pos.mpr ha).le).trans_eq ?_
  rw [mul_left_comm,inv_mul_cancel_left₀ ha.ne']

theorem fullCost_le (P : Pricing ν B) (T : Rate ν) (hd : d ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hr : r ≤ 1) (hx : exp (-(x/8)) ≤ a) (hc : |c/a| ≤ m) :
    |a⁻¹| * Short.cost P T C K H σ a r x d c ≤ fullCost P T C K H σ d m := by
  rw [Short.cost, mul_add, fullCost]
  refine add_le_add (wall_le hd ha (by linarith only [hr]) hx _) ?_
  rw [← mul_assoc,mul_left_comm,← abs_mul,← div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hd.1.le _)
  exact mul_le_mul (le_abs_self _) hc (abs_nonneg _) (abs_nonneg _)

theorem diffCost_le (P : Pricing ν B) (T : Rate ν) (hd : d ∈ Ioc (0:ℝ) 1)
    (ha : 0 < a) (hr : r ≤ 1) (hx : exp (-(x/8)) ≤ a) {v : ℝ} (hv : 0 ≤ v) :
    |a⁻¹| * (Short.fee P T C K H σ * Short.residual T a r x d * (v/d)^(σ/2)) ≤
      diffCost P T C K H σ d * (v/d)^(σ/2) := by
  rw [← mul_assoc,Short.residual,diffCost]
  exact mul_le_mul_of_nonneg_right (wall_le hd ha (by linarith only [hr,T.power.2]) hx _)
    (rpow_nonneg (div_nonneg hv hd.1.le) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
