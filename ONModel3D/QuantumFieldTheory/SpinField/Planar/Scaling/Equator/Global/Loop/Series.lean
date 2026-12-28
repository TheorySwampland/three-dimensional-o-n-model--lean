module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Pressure
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Sum the pressure estimates first on an arbitrary finite selection
of bands. The same bound applies to the full nonnegative series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop

open Filter Set
open scoped Topology

open Real

namespace Pressure

def band (q : ℝ) (j : ℕ) : ℝ := q * (2⁻¹ : ℝ) ^ j

def ratio : ℝ := (2⁻¹ : ℝ) ^ (1 / 125 : ℝ)

def cost (C m : ℝ) := 250 * C * m ^ (-1 / 1000 : ℝ) * (1 - ratio)⁻¹

private theorem ratio_pos : 0 < ratio := by
  unfold ratio
  exact rpow_pos_of_pos (by norm_num) _

private theorem ratio_lt : ratio < 1 := by
  unfold ratio
  exact rpow_lt_one (by norm_num) (by norm_num) (by norm_num)

variable {m B C q : ℝ} {a : ℕ → ℝ}

theorem threshold (B : ℝ) :
    ∀ᶠ x : ℝ in atTop, B * x ^ (-1 / 4 : ℝ) ≤ x ^ (-1 / 16 : ℝ) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 16)).eventually_ge_atTop B] with x hx hb
  refine (mul_le_mul_of_nonneg_right hb (rpow_pos_of_pos hx (-1 / 4)).le).trans_eq ?_
  rw [← rpow_add hx]
  norm_num

theorem tendsto_cost (C : ℝ) : Tendsto (cost C) atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).const_mul
    (250 * C)).mul_const (1 - ratio)⁻¹
  unfold cost
  simpa only [neg_div, mul_zero, zero_mul] using h

private theorem geometric {j : ℕ} {v : ℝ}
    (h : Arc m B C (band q j) v) (hm : 1 ≤ m) (hC : 0 ≤ C)
    (hB : B * m ^ (-1 / 4 : ℝ) ≤ m ^ (-1 / 16 : ℝ)) (hq : 0 < q) (hq' : q ≤ 1) :
    v ≤ (250 * C * m ^ (-1 / 1000 : ℝ)) * ratio ^ j := by
  have hm' := zero_lt_one.trans_le hm
  have hb : band q j ≤ (2⁻¹ : ℝ) ^ j :=
    mul_le_of_le_one_left (by positivity) hq'
  have hu := hb.trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hp : 0 < band q j := by unfold band; positivity
  refine (h.bound hm hC hB hp hu).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (rpow_le_rpow hp.le hb (by norm_num : (0 : ℝ) ≤ 1 / 125)).trans_eq ?_
  unfold ratio
  rw [← rpow_natCast_mul (by norm_num), mul_comm (j : ℝ), rpow_mul_natCast (by norm_num)]

/-- The set of bands may depend on the original mesh index.
No uniform lower cutoff is required. -/
theorem finite (J : Finset ℕ) (h : ∀ j ∈ J, Arc m B C (band q j) (a j))
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hB : B * m ^ (-1 / 4 : ℝ) ≤ m ^ (-1 / 16 : ℝ))
    (hq : 0 < q) (hq' : q ≤ 1) :
    ∑ j ∈ J, a j ≤ cost C m := by
  have hm' := zero_lt_one.trans_le hm
  refine (Finset.sum_le_sum fun j hj => geometric (h j hj) hm hC hB hq hq').trans ?_
  rw [← Finset.mul_sum, cost, ← tsum_geometric_of_lt_one ratio_pos.le ratio_lt]
  exact mul_le_mul_of_nonneg_left
    ((summable_geometric_of_lt_one ratio_pos.le ratio_lt).sum_le_tsum J
      (fun _ _ => pow_nonneg ratio_pos.le _)) (by positivity)

/-- Sum of the individual upper pressure readings. This does not
exchange an infinite series with the small-cell limit. -/
theorem series (h : ∀ j, Arc m B C (band q j) (a j)) (ha : ∀ j, 0 ≤ a j)
    (hm : 1 ≤ m) (hC : 0 ≤ C) (hB : B * m ^ (-1 / 4 : ℝ) ≤ m ^ (-1 / 16 : ℝ))
    (hq : 0 < q) (hq' : q ≤ 1) :
    Summable a ∧ ∑' j, a j ≤ cost C m := by
  have hs : Summable a := Summable.of_nonneg_of_le ha
    (fun j => geometric (h j) hm hC hB hq hq')
    ((summable_geometric_of_lt_one ratio_pos.le ratio_lt).mul_left _)
  exact ⟨hs, le_of_tendsto' hs.hasSum fun J => finite J (fun j _ => h j) hm hC hB hq hq'⟩

end Pressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop
end
