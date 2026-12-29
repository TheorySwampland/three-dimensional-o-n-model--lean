module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Moment.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Transport
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translate the part of a row within one mesh window back to the
origin. The remaining sites cost at most one axial reading each. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical NonGaussian Threshold MeasureTheory Finset
open StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction.Displacement.Report.White (translated_square)
open scoped Classical

variable {ν : Thermal.Bond.State} {β a s b J K C : ℝ} [IsBoundaryPhase β]

private theorem translate (hν : IsFreeBoundaryState β ν) (V : Finset Site)
    (R : ℕ) (x : Site) :
    (∑ y ∈ V, twoPoint ν (x-y)^2) ≤ (∑ y ∈ box R, twoPoint ν y^2) +
      V.card * axial ν R ^ 2 := by
  rw [← sum_filter_add_sum_filter_not V (fun y => y-x ∈ box R)]
  refine add_le_add ?_ ?_
  · simp_rw [show ∀ y, twoPoint ν (x-y) = twoPoint ν (y-x) from fun y => by
      rw [← twoPoint_neg hν (x-y),neg_sub]]
    exact translated_square ν fun _ hy => (mem_filter.mp hy).2
  refine (sum_le_sum (g := fun _ => axial ν R^2) fun y hy => ?_).trans ?_
  · rw [← twoPoint_neg hν (x-y),neg_sub]
    exact pow_le_pow_left₀ (twoPoint_nonneg hν _) (twoPoint_le_axial_of_notMem hν
      (mem_filter.mp hy).2) 2
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) (sq_nonneg _)

theorem moment_square (hν : IsFreeBoundaryState β ν) (ha : 0 < a) (hs : 0 < s)
    (hJ : 0 < J) (hK : 0 ≤ K) (ha₁ : a ≤ s) (ha₂ : a ≤ J*s)
    (hb : (∑ z ∈ box ⌈s/a⌉₊, twoPoint ν z ^ 2) ≤
      K * (⌈s/a⌉₊:ℝ)^3 * axial ν ⌈s/a⌉₊ ^ 2)
    (hc : b*b*axial ν ⌈s/a⌉₊ ≤ C) (x : Site) :
    (∑ y ∈ box ⌈J*s/a⌉₊, (a/s)^3 * (1+b*b*twoPoint ν (x-y))^(4/3:ℝ)) ≤
      J*(216 + 432*J^3 + 16*((K+216*J^3)*C^2)) := by
  let R := ⌈s/a⌉₊
  let V := box ⌈J*s/a⌉₊
  have hv : (V.card : ℝ) ≤ 216*J^3*(R:ℝ)^3 := by
    have h₁ := Thermal.Dose.volume (Nat.ceil_pos.mpr (div_pos (mul_pos hJ hs) ha))
    have h₂ : (⌈J*s/a⌉₊ : ℝ) ≤ 2*J*R := by
      refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ J*s/a)).le.trans ?_
      have h₃ := (one_le_div ha).mpr ha₂
      have h₄ := mul_le_mul_of_nonneg_left (Nat.le_ceil (s/a)) hJ.le
      rw [← mul_div_assoc] at h₄
      linarith
    exact h₁.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ 3)
      (by norm_num : (0:ℝ) ≤ 27)).trans_eq (by ring))
  refine moment_bound (twoPoint_nonneg hν) ha hs hJ ha₁ ha₂ ?_ x
  intro z
  rw [show (fun y => (b*b*twoPoint ν (z-y))^2) = fun y =>
    (b*b)^2 * twoPoint ν (z-y)^2 by funext y; rw [mul_pow],← mul_sum]
  have ht := (translate hν V R z).trans (add_le_add hb
    (mul_le_mul_of_nonneg_right hv (sq_nonneg _)))
  have hm := pow_le_pow_left₀ (mul_nonneg (mul_self_nonneg b) (axial_nonneg hν R)) hc 2
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ K+216*J^3))
    (by positivity : 0 ≤ (R:ℝ)^3))
  exact le_of_eq (by unfold R; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
