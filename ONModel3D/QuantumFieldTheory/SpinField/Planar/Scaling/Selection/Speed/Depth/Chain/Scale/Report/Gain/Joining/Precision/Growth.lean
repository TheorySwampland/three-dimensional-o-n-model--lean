module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed increase in the exponent absorbs the number of sites
in every linearly growing box. The block size and the base are fixed
before the slope of the box is chosen. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Real (exp log)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {D b : ℝ} {n i : ℕ}

theorem radius_le (hD : 0 ≤ D) (hn : n ≤ ⌈D * (1+(i:ℝ))⌉₊) :
    (n:ℝ) ≤ (D+1)*(1+(i:ℝ)) := by
  have h₁ : (n:ℝ) ≤ (⌈D * (1+(i:ℝ))⌉₊ : ℝ) := by exact_mod_cast hn
  have h₂ := (Nat.ceil_lt_add_one (show 0 ≤ D*(1+(i:ℝ)) by positivity)).le
  exact (h₁.trans h₂).trans (by linarith only [Nat.cast_nonneg (α := ℝ) i])

theorem enlarge_linear (m : ℕ) (hD : 0 ≤ D) (hn : n ≤ ⌈D * (1+(i:ℝ))⌉₊) :
    combine n m ≤ ⌈((D+1)*width m + m) * (1+(i:ℝ))⌉₊ := by
  refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ (Nat.le_ceil _))
  rw [combine,Nat.cast_add,Nat.cast_mul,add_mul ((D+1)*width m),mul_right_comm (D+1)]
  exact add_le_add (mul_le_mul_of_nonneg_right (radius_le hD hn) (Nat.cast_nonneg _))
    (le_mul_of_one_le_right (Nat.cast_nonneg _) (le_add_of_nonneg_right (Nat.cast_nonneg _)))

theorem linear_box_card (hb : 1 < b) (hD : 0 ≤ D) :
    ∃ K > (0:ℝ), ∀ i n : ℕ, n ≤ ⌈D * (1+(i:ℝ))⌉₊ →
      ((box n).card:ℝ) * b⁻¹^i ≤ K := by
  obtain ⟨L,hL,hl⟩ := Carrier.power_decay 3 (Real.log_pos hb)
  refine ⟨27*(D+2)^3*L,by positivity,fun i n hn => ?_⟩
  have hv : ((box n).card:ℝ) ≤ 27*((D+2)*(1+(i:ℝ)))^3 :=
    (Carrier.Balance.box_size (Nat.le_succ n)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
        linarith only [radius_le hD hn,Nat.cast_nonneg (α := ℝ) i]) 3) (by norm_num))
  have h₀ := Real.log_pos hb
  have he : (b⁻¹)^i = exp (-(log b*i)) := by
    rw [mul_comm,Real.exp_neg,Real.exp_natCast_mul,Real.exp_log (by linarith),inv_pow]
  rw [he]
  refine (mul_le_mul_of_nonneg_right hv (Real.exp_pos _).le).trans ?_
  rw [mul_pow,← mul_assoc (27:ℝ),mul_assoc ((27:ℝ)*(D+2)^3)]
  exact mul_le_mul_of_nonneg_left ((hl i (Nat.cast_nonneg _)).trans
    (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))))
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
