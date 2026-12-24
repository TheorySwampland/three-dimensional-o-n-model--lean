module

public import ONModel3D.StatisticalMechanics.Stiffness.Strip.Coefficient
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Row
public import ONModel3D.StatisticalMechanics.Stiffness.Span.Small
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Rows of a stretched exponential, and the mean error of positive signs outside a
region for a single height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Frozen (stretched stretched_nonneg stretched_dist summable_stretched)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {β b : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem row_le (hb : 0 < b) (Q : Finset Site) (x : Site) :
    ∑ y ∈ Q, stretched b (y - x) ≤ ∑' z, stretched b z := by
  have h1 := (summable_stretched hb).comp_injective (sub_left_injective (b := x))
  refine (h1.sum_le_tsum Q fun y _ => stretched_nonneg _ _).trans_eq ?_
  exact (Equiv.subRight x).tsum_eq (stretched b)

theorem total_nonneg (b : ℝ) : 0 ≤ ∑' z, stretched b z := tsum_nonneg (stretched_nonneg b)

/-- A row outside a ball. -/
theorem row_far (hb : 0 < b) {Q : Finset Site} {x : Site} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ y ∈ Q, l ≤ dist x y) : ∑ y ∈ Q, stretched b (y - x) ≤
      Real.exp (-(b / 2 * l ^ (1/4 : ℝ))) * ∑' z, stretched (b / 2) z := by
  have h1 (y : Site) (hy : y ∈ Q) : stretched b (y - x) ≤
      Real.exp (-(b / 2 * l ^ (1/4 : ℝ))) * stretched (b / 2) (y - x) := by
    rw [stretched_dist, stretched_dist, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl (h y hy)
      (by norm_num : (0:ℝ) ≤ 1/4)) (half_pos hb).le
    linarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (row_le (half_pos hb) Q x) (Real.exp_pos _).le

/-- Positive signs outside a region raise a height by little in the mean. -/
theorem exists_raise (hβ : 0 ≤ β) {v : SpinSpace N} (hv : ‖v‖ = 1) (hd : Span.HasDecay β E ν v) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ (Λ : Finset Site) (z : Site) (l : ℕ), move z (box l) ⊆ Λ →
      ∫ η, (Span.raised β Λ (amplitude v η) z - height β 0 (amplitude v η) z) ∂(shade E ν).toMeasure ≤
        C * Real.exp (-(c * (l:ℝ) ^ (1/4 : ℝ))) := by
  obtain ⟨C₀, c, hc, h0⟩ := hd
  let S := ∑' z, stretched (c / 2) z
  refine ⟨max C₀ 0 * S, c / 2, mul_nonneg (le_max_right _ _) (total_nonneg _), half_pos hc,
    fun Λ z l hl => ?_⟩
  have ha (η : SpinConfiguration N) (y : Site) : amplitude v η y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨abs_nonneg _, Local.amplitude_le_one hv η y⟩
  have hz : z ∈ Λ := hl (by
    have h := (mem_move (Λ := box l) z 0).mpr ((Pressure.box_mem_iff _ _).mpr fun j => by simp)
    rwa [add_zero] at h)
  have hfar (w : Site) (hw : w ∈ Local.layer Λ) : (l:ℝ) ≤ dist z w :=
    Span.le_dist_of_not_mem (r := 0) (i := z) (z := z) (by rw [zero_add]; exact hl) (by
      have h := (mem_move (Λ := box 0) z 0).mpr ((Pressure.box_mem_iff _ _).mpr fun j => by simp)
      rwa [add_zero] at h) (Finset.mem_sdiff.mp hw).2
  have hi (w : Site) := Span.integrable_covariance (E := E) (ν := ν) hβ v z w
  refine (integral_mono_of_nonneg (.of_forall fun η => sub_nonneg.mpr (Span.height_le_raised hβ
    (fun y => (ha η y).1) Λ z)) (integrable_finsetSum _ fun w _ => hi w)
      (.of_forall fun η => Span.raised_sub_le hβ (ha η) hz)).trans ?_
  rw [integral_finsetSum _ fun w _ => hi w]
  have h1 (w : Site) : ∫ η, covariance β 0 (amplitude v η) z w ∂(shade E ν).toMeasure ≤
      max C₀ 0 * stretched c (w - z) := by
    rw [stretched_dist]
    exact (h0 z w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine (Finset.sum_le_sum fun w _ => h1 w).trans ?_
  rw [← Finset.mul_sum, mul_assoc, mul_comm S]
  exact mul_le_mul_of_nonneg_left (row_far hc (Nat.cast_nonneg l) hfar) (le_max_right _ _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
