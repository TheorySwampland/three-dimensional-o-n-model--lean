module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Project.Arm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Retain one common price for truncation, the initial column, and the projected convolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project

open Finset Network WordJet PowerSeries
open Lag.Axis (fee fee_nonneg)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame κ} {N : Flow.Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V) {A δ ρ : ℝ} {m n k : ℕ}


def cost (k : ℕ) (ρ : ℝ) := (fee B+1) + fee B * charge κ k ρ + price B k

theorem charge_nonneg (κ : Type) [Fintype κ] (k : ℕ) (hρ : ρ < 1) :
    0 ≤ charge κ k ρ := by
  have h := sub_pos.mpr hρ
  unfold charge
  positivity

theorem cost_nonneg (k : ℕ) (hρ : ρ < 1) : 0 ≤ cost B k ρ :=
  add_nonneg (add_nonneg (add_nonneg (fee_nonneg B) zero_le_one)
    (mul_nonneg (fee_nonneg B) (charge_nonneg κ k hρ))) (price_nonneg B k)

theorem payment (k : ℕ) (hρ : ρ < 1) (hA : 1 ≤ A) (hm : (m:ℝ) ≤ A)
    (hδ : 0 ≤ δ) (ht : ρ^m ≤ δ) :
    (fee B+1)*δ + fee B * (charge κ k ρ * A^2 * ρ^m) + price B k * m * A * δ ≤
      cost B k ρ * A^2 * δ := by
  have hf := fee_nonneg B
  have hc := charge_nonneg κ k hρ
  have hp := price_nonneg B k
  have h₀ := zero_le_one.trans hA
  unfold cost
  calc
    _ ≤ (fee B+1)*A^2*δ + fee B * charge κ k ρ * A^2 * δ + price B k * A^2 * δ := by
      refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (add_nonneg hf zero_le_one) (one_le_pow₀ hA)) hδ
      · exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ht (mul_nonneg hc (sq_nonneg A))) hf).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm hp) h₀) hδ).trans_eq (by ring)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Project
end
