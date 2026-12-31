module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Half.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Noise.Projection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic cutoff in the fan parameter leaves room to
subtract two commutant operators and divide by a small amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip

open Filter MeasureTheory Real
open Fan (height budget capCost height_pos mass_pos height_gt)

variable {σ e k t : ℝ}

def gap (σ k : ℝ) := 32*π*(π+1)*height σ (k^2)/k

def widthCost (σ : ℝ) := 32*π*(π+1)*(5*Fan.mass σ+4)

theorem widthCost_pos (hσ : 0 < σ) : 0 < widthCost σ := by
  have := mass_pos hσ
  unfold widthCost
  positivity

theorem gap_pos (hσ : 0 < σ) (hk : 1 ≤ k) : 0 < gap σ k := by
  have := height_pos hσ (one_le_pow₀ hk (n := 2))
  have := zero_lt_one.trans_le hk
  unfold gap
  positivity

theorem gap_le (hσ : 0 < σ) (hk : 1 ≤ k) :
    gap σ k ≤ widthCost σ * (1+log k)/k := by
  rw [gap,widthCost,mul_assoc _ (5*Fan.mass σ+4)]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (zero_le_one.trans hk)
  rw [height,log_pow,Nat.cast_ofNat]
  linarith only [mul_nonneg (mass_pos hσ).le (log_nonneg hk)]

theorem budget_le (hσ : 0 < σ) (hk : 1 ≤ k) (hw : gap σ k ≤ 1) :
    budget (gap σ k) (height σ (k^2)) (k^2) ≤ exp (k/4) := by
  let l := height σ (k^2)
  let s := gap σ k
  have h₀ := zero_lt_one.trans_le hk
  have hl : 0 < l := height_pos hσ (one_le_pow₀ hk)
  have hs : 0 < s := gap_pos hσ hk
  have he : s*k = 32*π*(π+1)*l := div_mul_cancel₀ _ h₀.ne'
  have hb : exp (π*l)/(1/k^2) = exp (π*l+log (k^2)) := by
    rw [exp_add,exp_log (sq_pos_of_pos h₀),one_div,div_inv_eq_mul]
  have hu : π*l ≤ k/8 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    calc π*l*8 ≤ 32*π*(π+1)*l := by
          linarith only [mul_pos pi_pos hl,mul_pos (sq_pos_of_pos pi_pos) hl]
      _ = s*k := he.symm
      _ ≤ k := mul_le_of_le_one_left h₀.le hw
  have hv : (π*l+log (k^2)) * (1/(s/4/π)) ≤ k/8 := by
    calc (π*l+log (k^2)) * (1/(s/4/π)) ≤ (π*l+l) * (1/(s/4/π)) :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl
            (height_gt hσ (one_le_pow₀ hk)).le) (by positivity)
      _ = k/8 := by
          have hh : k = 32*π*(π+1)*l/s := (eq_div_iff hs.ne').mpr ((mul_comm _ _).trans he)
          rw [hh]
          field_simp
          ring
  change budget s l (k^2) ≤ _
  rw [budget,hb,← exp_mul,← exp_add,exp_le_exp]
  linarith only [hu,hv]

theorem room (hk : 32 ≤ k) : k * (2*exp (k/4)) ≤ exp k := by
  have hp : 0 ≤ k/4 := by linarith only [hk]
  have hh := pow_le_pow_left₀ (show 0 ≤ k/4+1 by positivity) (add_one_le_exp (k/4)) 2
  have hh' : 2*k ≤ exp (k/4)^2 := by
    linarith only [hh,sq_nonneg (k-32),hk]
  rw [mul_left_comm,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hh' (exp_pos _).le).trans ?_
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [hk]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Clip
