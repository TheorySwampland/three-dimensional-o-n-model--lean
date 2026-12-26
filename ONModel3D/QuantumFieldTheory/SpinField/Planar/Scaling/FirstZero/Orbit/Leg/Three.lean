module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Fixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Three

/-! One exterior positive leg and two equal negative legs leave
two balanced terms. Subtract the single-leg comparison to isolate
the mixed reading on the selected sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Pole (tip)
open Collision.Ring (factor)
open scoped Topology

variable {U : Tail} {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {Γ : Ring.Gauge} {a y : Point 2}

theorem response_three_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (hne : a ≠ y) {B : ℝ} (hB : 0 < B) (P N : List (Point 2)) :
    (8 * Γ.rate B ^ 2) * responseAt U ν z Γ B P N [a] [y,y] =
      2 * joint U ν z P (N ++ [y]) * joint U ν z [a] [y] + joint U ν z (P ++ [a]) (N ++ [y,y]) := by
  have hz (i j : ℕ) (hij : i ≠ j) :
      joint U ν z (List.replicate i a) (List.replicate j y) = 0 := by
    refine joint_unbalanced_sep U h ?_ (by simpa only [List.length_replicate] using hij)
    intro x hx hy
    exact hne ((List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hy))
  have he := Odd.blend_replicate (joint U ν z) P N [] [] a y 1 (1 + 1)
  rw [Odd.repeated_active_of_replicate _ _ _ _ _ hz] at he
  norm_num [Finset.sum_range_succ, joint_vacuum_sep U h, Nat.choose] at he
  rw [responseAt, he, Odd.normalAt]
  have hf := Γ.pos hB
  norm_num
  field_simp

theorem three_at (h : SampleAt ν S z μ Γ U) {K : ℝ} (hK : 0 < K)
    {a y : Point 2} (ha : 0 < a 0) (hy : 0 < y 0) (hne : a ≠ y) :
    Tendsto (fun v => joint U ν z [0,0,a] [v,y,y] / Γ.kernel 0 v -
      joint U ν z [0,a] [y,y] * legAt U ν z Γ tip v) (approach Γ K) (𝓝 0) := by
  have ha' : a ≠ 0 := fun e => ha.ne' (congrFun e 0)
  have hy' : y ≠ 0 := fun e => hy.ne' (congrFun e 0)
  obtain ⟨B, hB, had⟩ := Pole.three_admits ha' hy' hne
  let w : Ring.Wall := ⟨0, min (a 0) (y 0) / 2, true⟩
  have hx : w.gap 0 < 0 := sub_neg.mpr (half_pos (lt_min ha hy))
  have wa : 0 < w.gap a := sub_pos.mpr ((half_lt_self (lt_min ha hy)).trans_le (min_le_left ..))
  have wy : 0 < w.gap y := sub_pos.mpr ((half_lt_self (lt_min ha hy)).trans_le (min_le_right ..))
  have hf := fixed_at h hK had (by decide) hB hx (by simp [wa, wy])
  have ht := (hf.const_mul (8 * Γ.rate B ^ 2)).sub
    ((one_at h hK hy').const_mul (2 * joint U ν z [a] [y]))
  rw [mul_zero, mul_zero, sub_zero] at ht
  refine ht.congr fun v => ?_
  rw [packetAt, mul_sub, ← mul_div_assoc, ← mul_assoc (8 * Γ.rate B ^ 2),
    response_three_at U h.toSeparatedBound Γ hne had.pos,
    response_three_at U h.toSeparatedBound Γ hne had.pos]
  simp only [List.cons_append, List.nil_append, h.joint_pair hy'.symm, legAt]
  ring

theorem response_three (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hne : a ≠ y) {B : ℝ} (hB : 0 < B) (P N : List (Point 2)) :
    (8 * factor Δ B ^ 2) * response U ν z Δ B P N [a] [y,y] =
      2 * joint U ν z P (N ++ [y]) * joint U ν z [a] [y] + joint U ν z (P ++ [a]) (N ++ [y,y]) := by
  have _ := hg
  exact response_three_at U h.separated (Ring.homogeneous Δ) hne hB P N

theorem three (h : Sample ν S z μ Δ U)
    {a y : Point 2} (ha : 0 < a 0) (hy : 0 < y 0) (hne : a ≠ y) :
    Tendsto (fun v => joint U ν z [0,0,a] [v,y,y] / powerKernel Δ 0 v -
      joint U ν z [0,a] [y,y] * leg U ν z Δ tip v) (𝓝[≠] 0) (𝓝 0) := by
  rw [← approach_power h.toRegular]
  exact three_at h.general (by norm_num : (0 : ℝ) < 16) ha hy hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
