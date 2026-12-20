module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.FieldIntegral
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Insertion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Row

/-! Elimination of the spin at the origin in both numerators of
continuity/star.md, lines 15–22. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

def source {N : ℕ+} (L : Side) (β : ℝ) (y : Cube L) (η : PeriodicConfig N (Cube L)) : ℝ :=
  Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ

theorem source_continuous (N : ℕ+) (L : Side) (β : ℝ) (y : Cube L) :
    Continuous (source (N := N) L β y) :=
  (rest_continuous N L β).rexp.mul ((field_continuous N L β).inner (𝕜 := ℝ)
    (continuous_subtypeVal.comp (continuous_apply y)))

theorem pair_eliminate (N : ℕ+) (L : Side) (β : ℝ) {y : Cube L} (hy : y ≠ 0) :
    pair N β (project L) 0 y =
      ((∫ η, source L β y η * part (N.val+2) (‖field L β η‖ ^ 2) ∂spinProduct N (Cube L)) /
        (N.val : ℝ)) / torusPartition N β (project L) := by
  have hc : Continuous (fun η : PeriodicConfig N (Cube L) => ⟪(η 0).val, (η y).val⟫_ℝ) :=
    (continuous_subtypeVal.comp (continuous_apply 0)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply y))
  rw [pair, integral_torusLaw, origin_integral L β hc]
  simp only [Function.update_self, Function.update_of_ne hy, integral_field,
    ← mul_div_assoc, ← mul_assoc, integral_div, source]

theorem sum_eliminate (N : ℕ+) (L : Side) (β : ℝ) {y : Cube L} (hy : y ≠ 0) :
    (∑ a : Ray, β * pair N β (project L) (endpoint L a) y) =
      (∫ η, source L β y η * part N.val (‖field L β η‖ ^ 2) ∂spinProduct N (Cube L)) /
        torusPartition N β (project L) := by
  have hc : Continuous (fun η : PeriodicConfig N (Cube L) => ⟪field L β η, (η y).val⟫_ℝ) :=
    (field_continuous N L β).inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply y))
  rw [star_sum, integral_torusLaw, origin_integral L β hc]
  simp only [field_update, Function.update_of_ne hy, integral_const_mul,
    integral_partition, ← mul_assoc, source]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
