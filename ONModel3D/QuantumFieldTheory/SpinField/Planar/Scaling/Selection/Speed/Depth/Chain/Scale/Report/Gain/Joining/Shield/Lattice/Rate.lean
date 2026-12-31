module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common radius pays both kinds of marking and all candidate
lists. The number of color and stage pairs is bounded cubically
before the microscopic domain and its finest scale are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Filter
open Real (exp)
open Shield.Tree (arity steps)
open Mesh (capacity coefficient)
open scoped Topology

def theta (R : ℝ) := 1/R^30
def price (R : ℝ) := 1/R^20
def gain (R s : ℝ) := exp (-(R^s/2))

theorem amplitude :
    ∃ α > (0:ℝ), arity grid * α ≤ 1/2 ∧ steps grid*α ≤ exp (-1) := by
  have hs := Tree.step_pos grid
  have ha : 0 < arity grid := pow_pos (mul_pos grid.positive (by norm_num)) _
  let α := min ((1/2)/arity grid) (exp (-1)/steps grid)
  exact ⟨α,by unfold α; positivity,
    (le_div_iff₀' ha).mp (min_le_left _ _),(le_div_iff₀' hs).mp (min_le_right _ _)⟩

variable {J α s R : ℝ} {k m : ℕ}

theorem mark_cost :
    ∀ᶠ R : ℝ in atTop, ∀ m : ℕ, (2:ℝ)^m = R^40 →
      2*theta R*exp 2 ≤ price R ∧ exp (2 - ((2^m:ℕ):ℝ)*(theta R/16)) ≤ price R := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_pow_atTop (show (10:ℕ) ≠ 0 by decide)).eventually_ge_atTop (2*exp 2),
    stretch (by norm_num : (0:ℝ) < ((10:ℕ):ℝ)) (by norm_num : (0:ℝ) < 1/16)
      (exp 2) 20] with R hR ht hu
  intro m hm
  rw [Real.rpow_natCast] at hu
  unfold theta price
  constructor
  · rw [show R^30 = R^10*R^20 by rw [← pow_add],
      ← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),
      one_mul]
    exact mul_le_mul_of_nonneg_right ht (by positivity)
  rw [Nat.cast_pow,Nat.cast_two,hm,show R^40 = R^10*R^30 by rw [← pow_add],
    ← mul_div_assoc,mul_assoc,mul_one_div,div_self (by positivity : R^30 ≠ 0),mul_one,
    sub_eq_add_neg,Real.exp_add,le_div_iff₀ (by positivity)]
  exact (show _ = exp 2 * R^20 * exp (-(1/16*R^10)) by ring_nf).trans_le hu

theorem regular (hj : 0 ≤ J) (hs : 0 < s)
    (hα : 0 < α) (ha : arity grid*α ≤ 1/2) :
    ∀ᶠ R : ℝ in atTop, ∀ k m : ℕ, (k:ℝ) ≤ J*R^3 → (2:ℝ)^m = R^40 →
      Sweep.Rate (2^m) (theta R) (capacity R k (2*m)) (price R) (gain R s) ∧
      (capacity R k 1+1)*price R + arity grid*α^2 ≤ α ∧ 3*(8/theta R)*gain R s ≤ 1 := by
  let A := (coefficient J)^4
  filter_upwards [eventually_ge_atTop 1,mark_cost,
    (tendsto_pow_atTop (show (4:ℕ) ≠ 0 by decide)).eventually_ge_atTop ((A+1)/(α/2)),
    stretch hs (by norm_num : (0:ℝ) < 1/2) (A * exp 1) (2576+20),
    stretch hs (by norm_num : (0:ℝ) < 1/2) 24 30] with R hR h₁ h₂ h₃ h₄
  intro k m hk hm
  obtain ⟨hM,hD⟩ := Mesh.counts hR hj hk hm
  have hp := zero_lt_one.trans_le hR
  have hg : gain R s = exp (-(1/2*R^s)) := by unfold gain; rw [one_div,inv_mul_eq_div]
  refine ⟨⟨by unfold theta; positivity,by unfold capacity; positivity,(Real.exp_pos _).le,
    (h₁ m hm).1,(h₁ m hm).2,?_⟩,?_,?_⟩
  · rw [hg,price,le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (Real.exp_pos _).le) (Real.exp_pos _).le)
      (by positivity)).trans ?_
    rw [pow_add] at h₃
    unfold A at h₃
    convert h₃ using 1
    ac_rfl
  · have hu : A + 1 ≤ α/2*R^4 := (div_le_iff₀' (half_pos hα)).mp h₂
    have hm : (capacity R k 1+1)*price R ≤ α/2 := by
      rw [price,mul_one_div,div_le_iff₀ (by positivity),show R^20 = R^4*R^16 by rw [← pow_add],
        ← mul_assoc]
      refine (add_le_add hM (one_le_pow₀ hR (n := 16))).trans ?_
      rw [show (coefficient J)^4 * R^16 + R^16 = (A+1)*R^16 by unfold A; ring]
      exact mul_le_mul_of_nonneg_right hu (by positivity)
    linarith only [hm,mul_le_mul_of_nonneg_right ha hα.le]
  rw [theta,one_div,div_inv_eq_mul,hg]
  linarith only [h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
