module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Trade
import Mathlib.Tactic.Linarith

/-! Test a finite signed marginal on the signed indicator of its
large relative densities. The cost of the large set is independent of
the number of letters in the observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Finset Filter
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Classical Topology

variable {Ω : Type} [Fintype Ω] {w r : Ω → ℝ} {k d p : ℕ} {C B : ℝ}

def Estimate (w r : Ω → ℝ) (k d : ℕ) (C B : ℝ) :=
  ∀ n (f : Ω → ℝ), (∀ x, |f x| ≤ 1) →
    stageWeight k n * |∑ x, w x * r x * f x| ≤
      C * (stageWeight (k+d) n * ∑ x, w x * |f x|) + B

def large (r : Ω → ℝ) (t : ℝ) := univ.filter (fun x => t < |r x|)

theorem event (h : Estimate w r k d C B) (n : ℕ) (t : ℝ) :
    stageWeight k n * ∑ x ∈ large r t, w x * |r x| ≤
      C * (stageWeight (k+d) n * ∑ x ∈ large r t, w x) + B := by
  let f := fun x => if t < |r x| then (if 0 ≤ r x then (1:ℝ) else -1) else 0
  have he (x) : |f x| = if t < |r x| then 1 else 0 := by
    unfold f
    split
    · split <;> simp
    simp
  have hf (x) : w x * r x * f x = if t < |r x| then w x * |r x| else 0 := by
    unfold f
    split
    · split
      · rw [abs_of_nonneg ‹_›,mul_one]
      rw [abs_of_neg (lt_of_not_ge ‹_›),mul_neg,mul_neg,mul_one]
    rw [mul_zero]
  have hx := h n f (fun x => by rw [he]; split <;> simp)
  simp only [he,hf,mul_ite,mul_one,mul_zero,← sum_filter] at hx
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (weight_nonneg k n)).trans hx

def cut (C : ℝ) (d n : ℕ) := (C+1)*stageWeight (d+1) n

theorem cut_pos (hc : 0 ≤ C) (d n : ℕ) : 1 ≤ cut C d n :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left hc) (Meet.Reading.Orbit.weight_one ..)

theorem tail_bound (h : Estimate w r k d C B) (hw : ∀ x, 0 ≤ w x) (hc : 0 ≤ C)
    (n : ℕ) : stageWeight k n * ∑ x ∈ large r (cut C d n), w x ≤ B := by
  let S := large r (cut C d n)
  let P := ∑ x ∈ S, w x
  have he : (C * stageWeight d n + 1)*P ≤ ∑ x ∈ S, w x * |r x| := by
    unfold P
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    rw [mul_comm _ (w x)]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (mem_filter.mp hx).2.le) (hw x)
    rw [cut,add_mul,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (weight_le (Nat.le_succ d) _) hc)
      (Meet.Reading.Orbit.weight_one ..)
  have ht := (mul_le_mul_of_nonneg_left he (weight_nonneg k n)).trans (event h n (cut C d n))
  rw [weight_mul] at ht
  change stageWeight k n * P ≤ B
  change stageWeight k n * ((C * stageWeight d n + 1) * P) ≤
    C * (stageWeight k n * stageWeight d n * P) + B at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
