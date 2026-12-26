module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Fixed

/-! A single exterior positive leg and two equal negative legs
give two balanced assignments. Subtracting the one-leg limit removes
the assignment in which the positive leg is on the other sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole

open Filter QFTInfra.Foundation
open Cloud (joint)
open Collision.Ring (factor factor_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {a y : Point 2}

private theorem three_admits (ha : a ≠ 0) (hy : y ≠ 0) (hne : a ≠ y) :
    ∃ B : ℝ, B ≤ 1/2 ∧ Admits B B 5 [a] [y,y] := by
  obtain ⟨B, hB, ht⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/2)
    (lt_min (norm_pos_iff.mpr ha) (lt_min (norm_pos_iff.mpr hy) (dist_pos.mpr hne))))
  simp only [lt_min_iff] at ht
  have hd : B/4 < dist a y := by linarith only [ht.2.2.2, hB]
  exact ⟨B, ht.1.le, hB, le_rfl, by simp, le_rfl, by simp [ht.2.1], by simp [ht.2.2.1],
    by simp [hd]⟩

private theorem response_three (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hne : a ≠ y) {B : ℝ} (hB : 0 < B) (P N : List (Point 2)) :
    (8 * factor Δ B ^ 2) * Odd.response ν z Δ B P N [a] [y,y] =
      2 * joint ν z P (N ++ [y]) * joint ν z [a] [y] + joint ν z (P ++ [a]) (N ++ [y,y]) := by
  have hz (i j : ℕ) (hij : i ≠ j) :
      joint ν z (List.replicate i a) (List.replicate j y) = 0 := by
    refine Cloud.joint_unbalanced h hg ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact hne ((List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hy))
  have he := Odd.blend_replicate (joint ν z) P N [] [] a y 1 (1 + 1)
  rw [Odd.repeated_active_of_replicate _ _ _ _ _ hz] at he
  norm_num [Finset.sum_range_succ, Cloud.joint_vacuum h hg, Nat.choose] at he
  rw [Odd.response, he, Odd.normal]
  have hf := factor_pos Δ hB
  norm_num
  field_simp

theorem three (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    {a y : Point 2} (ha : 0 < a 0) (hy : 0 < y 0) (hne : a ≠ y) :
    Tendsto (fun v => joint ν z [0,0,a] [v,y,y] / powerKernel Δ 0 v -
      joint ν z [0,a] [y,y] * leg ν z Δ tip v) (𝓝[≠] 0) (𝓝 0) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  have hy' : y ≠ 0 := fun e => hy.ne' (congrFun e 0)
  obtain ⟨B, hB, had⟩ := three_admits ha' hy' hne
  let w : Ring.Wall := ⟨0, min (a 0) (y 0) / 2, true⟩
  have hx : w.gap 0 < 0 := sub_neg.mpr (half_pos (lt_min ha hy))
  have wa : 0 < w.gap a := sub_pos.mpr ((half_lt_self (lt_min ha hy)).trans_le (min_le_left ..))
  have wy : 0 < w.gap y := sub_pos.mpr ((half_lt_self (lt_min ha hy)).trans_le (min_le_right ..))
  have hf := fixed h hg hu hc had (by decide) hB hx (by simp [wa, wy])
  have ht := (hf.const_mul (8 * factor Δ B ^ 2)).sub
    ((one h hg hu hc hy').const_mul (2 * joint ν z [a] [y]))
  rw [mul_zero, mul_zero, sub_zero] at ht
  refine ht.congr fun v => ?_
  rw [packet, mul_sub, ← mul_div_assoc, ← mul_assoc (8 * factor Δ B ^ 2),
    response_three h.toRegular hg hne had.pos, response_three h.toRegular hg hne had.pos]
  simp only [List.cons_append, List.nil_append, Cloud.joint_pair h hg hu hy'.symm, leg]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole
