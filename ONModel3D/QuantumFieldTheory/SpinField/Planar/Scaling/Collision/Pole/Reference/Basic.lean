module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Definition

/-! With one exterior negative leg only the assignment to the first
copy survives. Its coefficient is one half, independently of the
inner word and without a separation assumption on that word. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open QFTInfra.Foundation Cloud
open Collision.Ring (factor factor_pos factor_antitone)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {y : Point 2}

theorem response_one (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (B : ℝ) (A D : List (Point 2)) (y : Point 2) :
    Odd.response ν z Δ B A D [] [y] = joint ν z A (D ++ [y]) / (2 * factor Δ B) := by
  have hz : joint ν z [] [y] = 0 := joint_unbalanced h hg (by simp) (by simp)
  have hb := Odd.blend_replicate (joint ν z) A D [] [] y y 0 1
  norm_num [Odd.repeated, Finset.sum_range_succ, hz, joint_vacuum h hg] at hb
  rw [Odd.response, hb, Odd.normal, List.length_singleton, pow_one]
  ring

theorem packet_one (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) (y v : Point 2) :
    packet ν z Δ (1/2) [] [y] v = base Δ * leg ν z Δ y v := by
  rw [packet, response_one h hg, base, leg, List.cons_append, List.nil_append]
  ring

theorem base_pos (Δ : ℝ) : 0 < base Δ :=
  div_pos one_pos (mul_pos zero_lt_two (factor_pos Δ (by norm_num)))

theorem base_le (hΔ : 0 < Δ) : base Δ ≤ 1 := by
  have hb : 1 ≤ factor Δ (1/2) :=
    (show (1:ℝ) = factor Δ 1 from (Real.one_rpow _).symm).trans_le
      (factor_antitone hΔ (by norm_num) (by norm_num))
  rw [base, div_le_iff₀ (by linarith only [hb])]
  linarith only [hb]

theorem Unit.ne_zero (hy : Unit Δ y) : y ≠ 0 := norm_pos_iff.mp (hy.norm.trans_gt zero_lt_one)

theorem wall_of_ne (hy : y ≠ 0) : ∃ w : Ring.Wall, w.gap 0 < 0 ∧ 0 < w.gap y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  change y i ≠ 0 at hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · refine ⟨⟨i, y i / 2, false⟩, ?_, ?_⟩ <;>
      simp only [Ring.Wall.gap, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply] <;>
      linarith only [hi]
  · refine ⟨⟨i, y i / 2, true⟩, ?_, ?_⟩ <;>
      simp only [Ring.Wall.gap, ↓reduceIte, Pi.zero_apply] <;> linarith only [hi]

theorem Unit.wall (hy : Unit Δ y) : ∃ w : Ring.Wall, w.gap 0 < 0 ∧ 0 < w.gap y :=
  wall_of_ne hy.ne_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
