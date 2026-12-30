module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Stations
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the angular width so the operator norm in the commutant
is at most the exponential of k. The width costs a quadratic power
of the source strength and a single logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan

open Real

variable {s k A B σ : ℝ}

def width (σ k : ℝ) : ℝ := 8*π*(π+1)*height σ k/k

theorem width_pos (hσ : 0 < σ) (hk : 1 ≤ k) : 0 < width σ k := by
  have := height_pos hσ hk
  have := zero_lt_one.trans_le hk
  unfold width
  positivity

theorem budget_le (hσ : 0 < σ) (hk : 1 ≤ k) (hw : width σ k ≤ 1) :
    budget (width σ k) (height σ k) k ≤ exp k := by
  let l := height σ k
  let s := width σ k
  have h₀ := zero_lt_one.trans_le hk
  have hl : 0 < l := height_pos hσ hk
  have hs : 0 < s := width_pos hσ hk
  have he : s*k = 8*π*(π+1)*l := div_mul_cancel₀ _ h₀.ne'
  have hb : exp (π*l)/(1/k) = exp (π*l+log k) := by
    rw [exp_add,exp_log h₀,one_div,div_inv_eq_mul]
  have hu : π*l ≤ k/2 := by
    rw [le_div_iff₀ two_pos]
    calc π*l*2 ≤ 8*π*(π+1)*l := by
          nlinarith only [mul_pos pi_pos hl,mul_pos (sq_pos_of_pos pi_pos) hl]
      _ = s*k := he.symm
      _ ≤ k := mul_le_of_le_one_left h₀.le hw
  have hv : (π*l+log k) * (1/(s/4/π)) ≤ k/2 := by
    calc (π*l+log k) * (1/(s/4/π)) ≤ (π*l+l) * (1/(s/4/π)) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl (height_gt hσ hk).le) (by positivity)
      _ = k/2 := by
          have hh : k = 8*π*(π+1)*l/s := (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans he)
          rw [hh]
          field_simp
          ring
  change budget s l k ≤ exp k
  rw [budget,hb,← exp_mul,← exp_add,exp_le_exp]
  exact (add_le_add hu hv).trans_eq (add_halves k)

def widthCost (B : ℝ) : ℝ := 8*π*(π+1)*(5*mass B + 2)

theorem widthCost_pos (hB : 0 < B) : 0 < widthCost B := by
  have := mass_pos hB
  unfold widthCost
  positivity

theorem width_le (hA : 1 ≤ A) (hB : 0 < B) (hk : 1 ≤ k) :
    A^2 * width (A*B) k ≤ widthCost B * A^4 * (1+log k)/k := by
  have hl := log_nonneg hk
  have h₀ := zero_lt_one.trans_le hk
  have h₂ : 1 ≤ A^2 := one_le_pow₀ hA
  have he : mass (A*B) = mass B * A^2 := by unfold mass; ring
  have hm : height (A*B) k ≤ (5*mass B+2) * (A^2 * (1+log k)) := by
    rw [height,he,← mul_assoc,add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (sq_nonneg _)
      (le_add_of_nonneg_right hl)) (mul_pos (by norm_num) (mass_pos hB)).le) ?_
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_left (add_nonneg zero_le_one hl) h₂)) two_pos.le
  calc A^2 * width (A*B) k = A^2 * (8*π*(π+1)) * height (A*B) k / k := by unfold width; ring
    _ ≤ A^2 * (8*π*(π+1)) * ((5*mass B+2) * (A^2 * (1+log k))) / k :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) h₀.le
    _ = _ := by unfold widthCost; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Fan
end
