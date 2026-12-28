module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! # Ratio and order of the two rounded terminal walls -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open scoped Topology

variable {C ξ t s : ℝ}

def span (C ξ t : ℝ) : ℝ := 2 * error ξ t ^ (-C)

theorem span_eq (C ξ t : ℝ) : span C ξ t = 2 * Real.exp (C * t ^ ξ) := by
  rw [span,error,← Real.exp_mul,neg_mul_neg,mul_comm (t ^ ξ)]

theorem span_one (hC : 0 < C) (ht : 0 ≤ t) (ξ : ℝ) : 1 ≤ span C ξ t := by
  rw [span_eq]
  exact one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_exp_iff.mpr (by positivity))

theorem terminal_mono : Monotone terminal :=
  fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)

private theorem terminal_ratio (hs : 0 ≤ s) {u : ℝ} (hu : t-s ≤ u) :
    (terminal t : ℝ) ≤ 2 * Real.exp u * terminal s := by
  have hf : Real.exp s / 2 < terminal s := Nat.div_two_lt_floor (Real.one_le_exp_iff.mpr hs)
  calc
    _ ≤ Real.exp t := Nat.floor_le (Real.exp_pos _).le
    _ ≤ Real.exp (u+s) := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp hu)
    _ = Real.exp u * Real.exp s := Real.exp_add _ _
    _ ≤ Real.exp u * (2 * terminal s) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    _ = _ := by ring

theorem late (hξ : ξ < 1) (C : ℝ) : ∀ᶠ t : ℝ in atTop, C * t^ξ ≤ t / 2 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hξ)).eventually_ge_atTop (2*C)] with t ht hp
  have hh := mul_le_mul_of_nonneg_right hp (Real.rpow_pos_of_pos ht ξ).le
  rw [← Real.rpow_add ht,sub_add_cancel,Real.rpow_one] at hh
  linarith

theorem time_range (hξ : ξ < 1) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ C * t^ξ →
      terminal (t/2) ≤ min (terminal t) (terminal s) ∧
        ((max (terminal t) (terminal s) : ℕ) : ℝ) ≤
          span C ξ t * ((min (terminal t) (terminal s) : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (0:ℝ),late hξ C] with t ht hb s hs
  have hl : t/2 ≤ s := by linarith only [hb,(abs_le.mp hs).1]
  have hs₀ := (div_nonneg ht zero_le_two).trans hl
  refine ⟨le_min (terminal_mono (half_le_self ht)) (terminal_mono hl),?_⟩
  rw [span_eq,Nat.cast_max,Nat.cast_min]
  rcases le_total t s with hu|hu
  · rw [max_eq_right (Nat.cast_le.mpr (terminal_mono hu)),min_eq_left (Nat.cast_le.mpr (terminal_mono hu))]
    exact terminal_ratio ht (abs_le.mp hs).2
  rw [max_eq_left (Nat.cast_le.mpr (terminal_mono hu)),min_eq_right (Nat.cast_le.mpr (terminal_mono hu))]
  exact terminal_ratio hs₀ (by linarith only [(abs_le.mp hs).1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
