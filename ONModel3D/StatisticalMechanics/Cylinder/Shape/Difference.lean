module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Transfer
import Mathlib.Tactic

/-! A comparison of the modulus of the first slice with that of the entire periodic cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter Real
open scoped Topology

variable {N L : ℕ+} {β ρ p c : ℝ} {r : ℕ}
open MeasureTheory
open Direction (layerMean)
open Stationary (law)

variable {μ ε : ℝ}

theorem deviation_le_periodic (N L : ℕ+) (β μ ε : ℝ) :
    (Periodic.law N L β (2 * L.val)).real {σ | ε ≤ |‖layerMean (Periodic.slice 0 σ)‖ - μ|} ≤
      (Periodic.law N L β (2 * L.val)).real {σ | ε/2 ≤ |‖PhaseDiagram.torusMean σ‖ - μ|} +
      (Periodic.law N L β (2 * L.val)).real {σ |
        ε/2 ≤ ‖layerMean (Periodic.slice 0 σ) - PhaseDiagram.torusMean σ‖} := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro σ hσ
  by_cases hu : ε/2 ≤ |‖PhaseDiagram.torusMean σ‖ - μ|
  · exact Or.inl hu
  refine Or.inr ?_
  have h := le_trans hσ (abs_sub_le _ ‖PhaseDiagram.torusMean σ‖ _)
  have hh := abs_norm_sub_norm_le (layerMean (Periodic.slice 0 σ)) (PhaseDiagram.torusMean σ)
  change ε/2 ≤ ‖layerMean (Periodic.slice 0 σ) - PhaseDiagram.torusMean σ‖
  linarith only [h,hu,hh]

theorem Typical.slice (h : Typical N β μ) (he : 0 < ε)
    (hb : Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
      (Periodic.law N L β (2 * L.val)).real {σ |
        ε/2 ≤ ‖layerMean (Periodic.slice 0 σ) - PhaseDiagram.torusMean σ‖}) widths (𝓝 0)) :
    Tendsto (fun L : ℕ+ => (L.val : ℝ)^d N *
      (Periodic.law N L β (2 * L.val)).real
        {σ | ε ≤ |‖layerMean (Periodic.slice 0 σ)‖ - μ|}) widths (𝓝 0) := by
  have hd := (h _ (half_pos he)).add hb
  rw [add_zero] at hd
  refine squeeze_zero' (.of_forall fun _ => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) measureReal_nonneg) ?_ hd
  filter_upwards with L
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (deviation_le_periodic N L β μ ε)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
