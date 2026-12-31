module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Tree.Roots
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The inner renewal always pays for a path of length R squared.
The ratio of its physical radii cancels, so the estimate is uniform
over every task and every subsequent depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Filter
open Real (exp)
open Shield.Tree (expense steps)
open Mesh (capacity)

variable {α s b J r R : ℝ} {h : ℕ}

def spacing (U : ℝ) (h : ℕ) := U/(100*h)

theorem inner_cost (ha : 0 < α) (hp : steps grid*α ≤ exp (-1))
    (hr : 0 < r) (hR : 1 ≤ R) (hh : (h:ℝ) = R^2) :
    expense grid r (spacing r h) α h ≤ grid.constant*101^3*α * R^6 * exp (-(R^2)) := by
  have h₀ := zero_lt_one.trans_le hR
  have h₁ : 0 < (h:ℝ) := hh.symm ▸ (by positivity : 0 < R^2)
  have he : r / spacing r h = 100*h := by
    unfold spacing
    field_simp
  have hu : (1 + r / spacing r h)^3 ≤ (101*R^2)^3 := by
    rw [he,hh]
    exact pow_le_pow_left₀ (by positivity) (by linarith only [one_le_pow₀ hR (n := 2)]) _
  have hs : (steps grid*α)^h ≤ exp (-(R^2)) := by
    refine (pow_le_pow_left₀ (mul_nonneg (Tree.step_pos _).le ha.le) hp h).trans_eq ?_
    rw [← Real.exp_natCast_mul,hh,mul_neg_one]
  have hg := grid.positive
  exact (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hg.le) ha.le)
    hs (pow_nonneg (mul_nonneg (Tree.step_pos _).le ha.le) _) (by positivity)).trans_eq (by ring)

theorem inner_decay (ha : 0 < α) (hp : steps grid*α ≤ exp (-1)) (b : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ r > (0:ℝ), ∀ h : ℕ, (h:ℝ) = R^2 →
      expense grid r (spacing r h) α h ≤ exp (-(b*R)) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (2*b),
    stretch (by norm_num : (0:ℝ) < ((2:ℕ):ℝ)) (by norm_num : (0:ℝ) < 1/2)
      (grid.constant*101^3*α) 6] with R hR hb he
  intro r hr h hh
  rw [Real.rpow_natCast] at he
  refine (inner_cost ha hp hr hR hh).trans ?_
  have hc := mul_le_mul_of_nonneg_right hb (zero_le_one.trans hR)
  rw [show -(R^2) = -(1/2*R^2) + -(1/2*R^2) by ring,Real.exp_add,← mul_assoc]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le he).trans
    (Real.exp_le_exp.mpr (by linarith only [hc]))

theorem inner_price (hj : 0 ≤ J) (hs : 0 < s) (hs' : s ≤ 1)
    (ha : 0 < α) (ht : Tree.arity grid*α ≤ 1/2) (hp : steps grid*α ≤ exp (-1)) (b : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ k m : ℕ, (k:ℝ) ≤ J*R^3 → (2:ℝ)^m = R^40 →
      ∀ r > (0:ℝ), ∀ h : ℕ, (h:ℝ) = R^2 →
      Sweep.Price (2^m) (theta R) (capacity R k (2*m)) (price R) (gain R s)
        (exp (-(b*R))) (expense grid r (spacing r h) α h) := by
  filter_upwards [eventually_ge_atTop 1,regular hj hs ha ht,inner_decay ha hp b,
    inner_decay ha hp 1,stretch zero_lt_one zero_lt_one 8 30] with R hR H he huv ht
  intro k m hk hm r hr h hh
  obtain ⟨h₁,_,h₂⟩ := H k m hk hm
  have h₀ := zero_lt_one.trans_le hR
  have hv := huv r hr h hh
  rw [one_mul] at hv
  refine ⟨h₁,by unfold theta; positivity,Real.exp_pos _,?_,hv.trans ?_,he r hr h hh,
    hv.trans ?_,h₂⟩
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  · rw [theta,le_div_iff₀ (by norm_num : (0:ℝ) < 8),le_div_iff₀ (by positivity)]
    rw [Real.rpow_one,one_mul] at ht
    linarith only [ht]
  unfold gain
  rw [sq,← Real.exp_add]
  have hr := Real.rpow_le_rpow_of_exponent_le hR hs'
  rw [Real.rpow_one] at hr
  rw [← neg_add,add_halves]
  exact Real.exp_le_exp.mpr (neg_le_neg hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
