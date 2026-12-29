module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Entropy.Marginal
import Mathlib.Tactic.Ring

/-! Average a finite table over the digits that are not retained. The
average keeps the unit bound, and two laws of the retained digits test it
with an error given by the square roots of their masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full

open Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits)
open Hole.Entropy (sum_weight_mul_restrict weight_restrict_le)

variable {α : Type} [DecidableEq α] {T D : Finset α} (μ : ProbabilityMeasure (α → Bool))
    (h : T ⊆ D) (f : Pattern D → ℝ)

def fiber (z : Pattern T) : ℝ :=
  ∑ w : Pattern D, if restrictBits h w = z then weight μ w * f w else 0

def average (z : Pattern T) : ℝ := fiber μ h f z / weight μ z

private theorem fiber_one (z : Pattern T) : fiber μ h (fun _ => 1) z = weight μ z := by
  have he := sum_weight_mul_restrict μ h (fun a => if a = z then (1 : ℝ) else 0)
  simpa only [fiber, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] using he

private theorem fiber_le (hf : ∀ w, |f w| ≤ 1) (z : Pattern T) : |fiber μ h f z| ≤ weight μ z := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => ?_).trans_eq (fiber_one μ h z))
  by_cases hw : restrictBits h w = z
  · rw [ite_eq_left hw, ite_eq_left hw, abs_mul, abs_of_nonneg (weight_nonneg μ w)]
    exact mul_le_mul_of_nonneg_left (hf w) (weight_nonneg μ w)
  · rw [ite_eq_right hw, ite_eq_right hw, abs_zero]

theorem average_le (hf : ∀ w, |f w| ≤ 1) (z : Pattern T) : |average μ h f z| ≤ 1 := by
  rw [average, abs_div, abs_of_nonneg (weight_nonneg μ z)]
  exact div_le_one_of_le₀ (fiber_le μ h f hf z) (weight_nonneg μ z)

private theorem weight_average (z : Pattern T) : weight μ z * average μ h f z = fiber μ h f z := by
  by_cases hz : weight μ z = 0
  · rw [hz, zero_mul]
    refine (sum_eq_zero fun w _ => ?_).symm
    by_cases hw : restrictBits h w = z
    · have he : weight μ w = 0 := le_antisymm
        ((weight_restrict_le μ h w).trans_eq (by rw [hw, hz])) (weight_nonneg μ w)
      rw [ite_eq_left hw, he, zero_mul]
    · exact ite_eq_right hw
  · exact mul_div_cancel₀ _ hz

/-- A test on the retained digits only sees the average. -/
theorem average_test (g : Pattern T → ℝ) :
    (∑ w : Pattern D, weight μ w * (g (restrictBits h w) * f w)) =
      ∑ z : Pattern T, weight μ z * (g z * average μ h f z) := by
  have hz (z : Pattern T) : weight μ z * (g z * average μ h f z) =
      ∑ w : Pattern D, if restrictBits h w = z then weight μ w * (g z * f w) else 0 := by
    rw [show weight μ z * (g z * average μ h f z) = g z * (weight μ z * average μ h f z) by ring,
      weight_average, fiber, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    split_ifs
    · ring
    · exact mul_zero _
  simp only [hz]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by simp only [sum_ite_eq, mem_univ, ite_true]

private theorem weight_le_one (z : Pattern T) : weight μ z ≤ 1 :=
  (single_le_sum (fun z _ => weight_nonneg μ z) (mem_univ z)).trans_eq (sum_weight μ T)

theorem compare (ν : ProbabilityMeasure (α → Bool)) (g : Pattern T → ℝ) (hg : ∀ z, |g z| ≤ 1) :
    |(∑ z : Pattern T, weight μ z * g z) - ∑ z : Pattern T, weight ν z * g z| ≤
      2 * ∑ z : Pattern T, |Real.sqrt (weight μ z) - Real.sqrt (weight ν z)| := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  let a := Real.sqrt (weight μ z)
  let b := Real.sqrt (weight ν z)
  have ha : 0 ≤ a ∧ a ≤ 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (weight_le_one μ z)⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (weight_le_one ν z)⟩
  have he : weight μ z * g z - weight ν z * g z = (a - b) * (a + b) * g z := by
    rw [← Real.sq_sqrt (weight_nonneg μ z), ← Real.sq_sqrt (weight_nonneg ν z)]
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (add_nonneg ha.1 hb.1)]
  have h₂ : |a - b| * (a + b) ≤ 2 * |a - b| := by
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by linarith only [ha.2, hb.2]) (abs_nonneg _)
  exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (add_nonneg ha.1 hb.1)) (hg z)).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full
end
