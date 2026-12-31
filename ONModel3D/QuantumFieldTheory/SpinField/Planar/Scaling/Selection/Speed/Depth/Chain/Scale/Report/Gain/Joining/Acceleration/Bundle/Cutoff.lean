module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion

/-! The explicit radius for the assembled activity depends only on the
geometric rate of the expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion

open Network Network.Flow
open scoped NNReal ENNReal

variable {κ : Type} {F : Frame κ} {u r A : ℝ}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : Expansion F u r A G)

theorem coefficient_bound (n : ℕ) : ‖e.series.terms n‖ ≤ e.rate^n :=
  assemble_bound (fun X => e.terms X n) e.positive (pow_nonneg e.scale.le n) (e.bound n)

def cutoff : ℝ≥0 := ⟨e.rate⁻¹,(inv_pos.mpr e.scale).le⟩

theorem cutoff_pos : 0 < e.cutoff := inv_pos.mpr e.scale

theorem cutoff_le : (e.cutoff : ℝ≥0∞) ≤ e.series.terms.radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ 1
  intro n
  refine (mul_le_mul_of_nonneg_right (e.coefficient_bound n) (pow_nonneg e.cutoff.property n)).trans_eq ?_
  change _ * (e.rate⁻¹)^n = 1
  rw [← mul_pow,mul_inv_cancel₀ e.scale.ne',one_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Expansion
end
