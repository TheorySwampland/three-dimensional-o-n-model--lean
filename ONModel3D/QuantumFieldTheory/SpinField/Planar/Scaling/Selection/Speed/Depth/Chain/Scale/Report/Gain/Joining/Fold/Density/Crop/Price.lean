module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single cutoff on the complete product of the unchanged legs retains one fixed factor per leg. The extra moment pays for the desired error independently of the number of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Crop

set_option maxHeartbeats 1000000

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω : Type*} {T : Finset Ω} {q : Ω → ℝ}
    {f g : Ω → Direction} {B M ε H : ℝ} {n j k r d : ℕ}

def cut (B ε : ℝ) (k j n : ℕ) (v : Direction) : Direction :=
  if testNorm k 1 v ≤ exp (ε*j)*B^n then v else 0

theorem cut_bound (hB : 1 ≤ B) (ε : ℝ) (k j n : ℕ) (v : Direction) :
    testNorm k 1 (cut B ε k j n v) ≤ exp (ε*j)*B^n := by
  unfold cut
  split
  · exact ‹_›
  rw [map_zero]
  exact mul_nonneg (exp_pos _).le (pow_nonneg (zero_le_one.trans hB) _)

theorem cut_loss (hB : 1 ≤ B) (hr : 0 < r) (ε : ℝ) (k j n d : ℕ) (v : Direction) :
    testNorm k 1 (v-cut B ε k j n v)^r * (exp (ε*j)*B^n)^d ≤
      testNorm k 1 v^(r+d) := by
  unfold cut
  split
  · rw [sub_self,map_zero,zero_pow hr.ne',zero_mul]
    exact pow_nonneg (apply_nonneg ..) _
  rename_i h
  rw [sub_zero,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_nonneg (exp_pos _).le (pow_nonneg (zero_le_one.trans hB) _)) (le_of_not_ge h) _)
    (pow_nonneg (apply_nonneg ..) _)

def extra (M ε : ℝ) (r : ℕ) := ⌈(M+ε/2)*r/(ε/2)⌉₊

theorem extra_enough (hε : 0 < ε) (M : ℝ) (r : ℕ) :
    (M+ε/2)*r ≤ extra M ε r * (ε/2) :=
  (div_le_iff₀ (half_pos hε)).mp (Nat.le_ceil _)

theorem price (hB : 1 ≤ B) (hε : 0 < ε) (M : ℝ) (n j r : ℕ) :
    (exp (ε/2*j)*B^n)^(r+extra M ε r) ≤
      (exp (-M*j)*B^n)^r * (exp (ε*j)*B^n)^(extra M ε r) := by
  have h := mul_le_mul_of_nonneg_right (extra_enough hε M r) (Nat.cast_nonneg (α := ℝ) j)
  simp only [mul_pow,← Real.exp_natCast_mul]
  rw [mul_mul_mul_comm (exp _) _ (exp _),← Real.exp_add,← pow_add,Nat.cast_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (pow_nonneg (pow_nonneg (zero_le_one.trans hB) _) _)
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Crop
end
