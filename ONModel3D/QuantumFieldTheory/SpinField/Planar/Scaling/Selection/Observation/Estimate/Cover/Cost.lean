module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Singular.Growth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cost of the smaller prediction radius for a reference pair
uses a single inverse separation. The outer cutoff at the two
physical positions uses one factor of polynomial growth per leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover

open Critical

variable {n H J m : ℕ} {a : Spacing} {s h : ℝ}

theorem position (a : Spacing) (x : Fin 2 → Site) :
    let K := 4 * Singular.growth a 1 x
    1 ≤ K ∧ (∀ i, a.val * ‖x i‖ ≤ K/4) ∧ K^2 = 16 * Singular.growth a 2 x := by
  have ha : 0 < a.val := a.property
  have h₀ : 0 ≤ a.val * ‖x 0‖ := by positivity
  have h₁ : 0 ≤ a.val * ‖x 1‖ := by positivity
  have h₂ := mul_nonneg h₀ h₁
  simp only [Singular.growth,Fin.prod_univ_two,pow_one,jointPoint,norm_sample_site]
  refine ⟨by linarith only [h₀,h₁,h₂],?_,by ring⟩
  intro i
  fin_cases i
  · change a.val * ‖x 0‖ ≤ _
    linarith only [h₀,h₁,h₂]
  · change a.val * ‖x 1‖ ≤ _
    linarith only [h₀,h₁,h₂]

theorem step_inverse (a : Spacing) (hj : 4096 ≤ J) (hH : 32*J ≤ H) :
    (a.val * stepRadius H J)⁻¹ ≤ 32 * (J:ℝ) * (a.val * H)⁻¹ := by
  obtain ⟨hl,hu⟩ := step_bounds hj hH
  have ha : 0 < a.val := a.property
  have h₁ : 0 < H := by omega
  have h₂ : 0 < stepRadius H J := by omega
  have hh : (H:ℝ) ≤ 32 * (J:ℝ) * stepRadius H J := by exact_mod_cast hu
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity),
    div_mul_eq_mul_div,one_le_div (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh ha.le]

namespace Sizes

variable (u : Sizes a s h m)

include u

theorem word_inverse : (a.val * wordRadius a h)⁻¹ ≤ 16/h := by
  have hh := u.positive.trans_le u.fixed
  have hp := (half_pos hh).trans_le u.word_bounds.1
  rw [inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,one_le_div hh]
  linarith only [u.word_bounds.1,hh]

theorem word_cost {x : Fin n → Site} (p : Layout m (wordRadius a h) (horizon a s) x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) :
    (a.val * stepRadius (wordRadius a h) J)⁻¹ ≤ 512*(J:ℝ)/h := by
  refine (step_inverse a hj (p.large_step hj hm).2).trans
    ((mul_le_mul_of_nonneg_left u.word_inverse (by positivity)).trans_eq ?_)
  ring

theorem pair_inverse {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) (horizon a s) x) :
    (a.val * pairRadius a h x)⁻¹ ≤ 16/h * Singular.cost a x := by
  have hh := u.positive.trans_le u.fixed
  have ha : 0 < a.val := a.property
  have h₀ : 1 ≤ pairRadius a h x := (by norm_num : 1 ≤ 8).trans p.wide
  have hf : 1 ≤ dist (x 1) (x 0) / 8 :=
    (Nat.one_le_floor_iff _).mp (h₀.trans (min_le_right ..))
  have hd : 0 < dist (x 1) (x 0) := by linarith only [hf]
  rw [Singular.cost,dist_sample_site,pairRadius]
  rcases le_total (wordRadius a h) ⌊dist (x 1) (x 0) / 8⌋₊ with h₁|h₁
  · rw [min_eq_left h₁]
    exact u.word_inverse.trans (le_mul_of_one_le_right
      (by positivity) (le_add_of_nonneg_right (by positivity)))
  rw [min_eq_right h₁]
  have ht := Nat.div_two_lt_floor hf
  have hp := mul_pos ha ((by positivity : 0 < dist (x 1) (x 0)/8/2).trans ht)
  refine le_trans ?_ (mul_le_mul (show (16:ℝ) ≤ 16/h from
    le_div_self (by norm_num) hh u.unit) (le_add_of_nonneg_left zero_le_one)
    (by positivity) (by positivity))
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ hp,div_mul_eq_mul_div,one_le_div (by positivity)]
  linarith only [mul_lt_mul_of_pos_left ht ha]

theorem pair_cost {x : Fin 2 → Site} (p : Layout m (pairRadius a h x) (horizon a s) x)
    (hj : 4096 ≤ J) (hm : 16*J ≤ m) :
    (a.val * stepRadius (pairRadius a h x) J)⁻¹ ≤ 512 * (J:ℝ) / h * Singular.cost a x := by
  refine (step_inverse a hj (p.large_step hj hm).2).trans
    ((mul_le_mul_of_nonneg_left (u.pair_inverse p) (by positivity)).trans_eq ?_)
  ring

end Sizes

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover
