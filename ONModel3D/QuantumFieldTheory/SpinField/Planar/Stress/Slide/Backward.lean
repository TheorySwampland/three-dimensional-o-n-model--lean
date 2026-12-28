module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Backward propagation on arithmetic progressions

Control of the last difference and of all the differences at a terminal
point fills a square by the elementary forward difference recursion.
Only the side length of the square enters the cost.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open Filter Function
open scoped Topology

variable {f : ℕ → ℝ} {m : ℕ} {B : ℝ}

/-- Propagate down the two edges of the square of lattice samples and orders. -/
theorem backward (hB : 0 ≤ B) (htop : ∀ j ≤ m, |(fwdDiff 1)^[m] f j| ≤ B)
    (hend : ∀ k ≤ m, |(fwdDiff 1)^[k] f m| ≤ B) :
    |f 0| ≤ 2 ^ (2 * m) * B := by
  have h (r j k : ℕ) (hj : j ≤ m) (hk : k ≤ m) (hr : 2 * m ≤ j + k + r) :
      |(fwdDiff 1)^[k] f j| ≤ 2 ^ r * B := by
    induction r generalizing j k with
    | zero =>
      have : k = m := by omega
      simpa only [this,pow_zero,one_mul] using htop j hj
    | succ r ih =>
      have he : B ≤ 2 ^ (r + 1) * B :=
        le_mul_of_one_le_left hB (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
      rcases eq_or_lt_of_le hj with rfl | hj
      · exact (hend k hk).trans he
      rcases eq_or_lt_of_le hk with rfl | hk
      · exact (htop j hj.le).trans he
      have h₁ := ih (j + 1) k hj hk.le (by omega)
      have h₂ := ih j (k + 1) hj.le hk (by omega)
      rw [iterate_succ_apply',fwdDiff] at h₂
      have h₃ := abs_sub_le ((fwdDiff 1)^[k] f j) ((fwdDiff 1)^[k] f (j+1)) 0
      rw [sub_zero,sub_zero,abs_sub_comm] at h₃
      rw [pow_succ]
      linarith only [h₁,h₂,h₃]
  exact h (2*m) 0 0 (Nat.zero_le _) (Nat.zero_le _) (by omega)

theorem terminal_difference {F : ℕ → ℕ → ℝ} {l : ℕ}
    (h : ∀ t, m ≤ t → t ≤ m + l → Tendsto (fun j => F j t) atTop (𝓝 0)) :
    ∀ k ≤ l, Tendsto (fun j => (fwdDiff 1)^[k] (F j) m) atTop (𝓝 0) := by
  suffices aux : ∀ k t, m ≤ t → t + k ≤ m + l →
      Tendsto (fun j => (fwdDiff 1)^[k] (F j) t) atTop (𝓝 0) from
    fun k hk => aux k m le_rfl (by omega)
  intro k
  induction k with
  | zero => exact fun t ht ht' => h t ht ht'
  | succ k ih =>
    intro t ht ht'
    simp only [iterate_succ_apply', fwdDiff]
    simpa only [sub_zero] using
      (ih (t + 1) (by omega) (by omega)).sub (ih t ht (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
