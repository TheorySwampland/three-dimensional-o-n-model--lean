module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Price
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Advance from any negative cutoff to the endpoint on a geometric
sequence. The same construction serves the full sweep and the two
end portions left after a strong-source opening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Filter Real Biarc
open Pivot.Tent (window)
open scoped Topology

def ratio := (1:ℝ)-1/10^13
def cutoff (x : ℝ) (n : ℕ) := x*ratio^n
def scale (x : ℝ) (n : ℕ) := length (cutoff x n)

variable {w x : ℝ} {n : ℕ}

theorem ratio_mem : ratio ∈ Ioo (0:ℝ) 1 := by norm_num [ratio]

theorem cutoff_zero (x : ℝ) : cutoff x 0 = x := by simp [cutoff]

theorem cutoff_next (x : ℝ) (n : ℕ) :
    cutoff x (n+1) = cutoff x n + scale x n / 100000 := by
  unfold scale length cutoff
  rw [pow_succ]
  unfold ratio
  ring

theorem cutoff_negative (hx : x < 0) (n : ℕ) : cutoff x n < 0 :=
  mul_neg_of_neg_of_pos hx (pow_pos ratio_mem.1 _)

theorem scale_pos (hx : x < 0) (n : ℕ) : 0 < scale x n :=
  length_pos (cutoff_negative hx n)

theorem cutoff_mono (hx : x < 0) : Monotone (cutoff x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [cutoff_next]
  exact le_add_of_nonneg_right (div_nonneg (scale_pos hx _).le (by norm_num))

theorem cutoff_mem (hx : x ∈ Ico (start w) 0) (n : ℕ) :
    cutoff x n ∈ Ico (start w) 0 :=
  ⟨hx.1.trans (by simpa only [cutoff_zero] using cutoff_mono hx.2 (Nat.zero_le n)),
    cutoff_negative hx.2 n⟩

theorem cutoff_short (hx : x < 0) (n : ℕ) :
    cutoff x (n+1) ≤ cutoff x n + scale x n/50000 := by
  rw [cutoff_next]
  linarith only [scale_pos hx n]

theorem cutoff_tendsto (x : ℝ) : Tendsto (cutoff x) atTop (𝓝 0) := by
  change Tendsto (fun n => x*ratio^n) atTop (𝓝 0)
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one ratio_mem.1.le ratio_mem.2).const_mul x

theorem scale_eq (x : ℝ) (n : ℕ) : scale x n = length x * ratio^n := by
  unfold scale length cutoff
  ring

theorem scale_le (hx : x < 0) (n : ℕ) : scale x n ≤ -x := by
  have hi := cutoff_mono hx (Nat.zero_le n)
  rw [cutoff_zero] at hi
  unfold scale length
  linarith only [hi,hx]

theorem start_mem (hw : 0 < w) : start w ∈ Ico (start w) 0 :=
  ⟨le_rfl,by unfold start; linarith only [hw]⟩

theorem scale_start (hw : 0 < w) (n : ℕ) : scale (start w) n ≤ w := by
  refine (scale_le (start_mem hw).2 n).trans ?_
  unfold start
  linarith only [hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
