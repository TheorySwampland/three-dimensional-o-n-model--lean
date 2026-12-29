module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Comb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fine set of time windows has bounded weights and a fixed
number of translates of this set average to one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Real (smoothTransition)
open Filter
open scoped Topology

variable {L : ℕ} {w : ℝ}

theorem smooth_comb (L R : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (comb L R) :=
  contDiff_const.mul (ContDiff.sum fun _ _ =>
    smooth_bump.comp (contDiff_id.add contDiff_const))

theorem comb_le (hl : 0 < L) (R : ℕ) (t : ℝ) : comb L R t ≤ L := by
  have he := Finset.single_le_sum (f := fun i : ℕ => comb L R (t+i))
    (fun _ _ => comb_nonneg ..) (Finset.mem_range.mpr hl)
  rw [Nat.cast_zero,add_zero,comb_sum] at he
  exact he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    ((sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)))

def reach (n : ℕ) := (n+1)^2

def speed (L : ℕ) (w : ℝ) (n : ℕ) := (L:ℝ)*((n:ℝ)+1)/w

def mask (L : ℕ) (w a c : ℝ) (n : ℕ) (t : ℝ) :=
  comb L (reach n) (speed L w n * (t-a) - c)

theorem speed_pos (hl : 0 < L) (hw : 0 < w) (n : ℕ) : 0 < speed L w n := by
  unfold speed
  positivity

theorem smooth_mask (L : ℕ) (w a c : ℝ) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (mask L w a c n) :=
  (smooth_comb L _).comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)).sub contDiff_const)

theorem mask_le (hl : 0 < L) (w a c : ℝ) (n : ℕ) (t : ℝ) :
    |1 - mask L w a c n t| ≤ 1 + L := by
  exact (abs_sub _ _).trans (add_le_add (by simp)
    ((abs_of_nonneg (comb_nonneg ..)).trans_le (comb_le hl _ _)))

theorem speed_top (hl : 0 < L) (hw : 0 < w) : Tendsto (speed L w) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact (ht.const_mul_atTop (Nat.cast_pos.mpr hl)).atTop_div_const hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
