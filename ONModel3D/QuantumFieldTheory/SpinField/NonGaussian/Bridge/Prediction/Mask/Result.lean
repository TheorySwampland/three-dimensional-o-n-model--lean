module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Mask.Path

/-! One-sided covariance comparison for arbitrary prescribed planar spins on the observed vertices. Both the covariance and the restricted path integral keep their boundary partition factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open scoped Topology ComplexConjugate InnerProductSpace ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
variable (g : Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2)

theorem covariance_eq (i : Fin 2) {a b : I} (ha : a ∉ S) (hb : b ∉ S) :
    2 * covarianceMass g S ξ i a b = fixedFactor g S ξ *
      (Clone.fluctuation (coefficients g S ξ 1) a b (unit i) / normal g S ξ 1) := by
  have h₀ := normal_pos g S ξ 1
  have hc := factor_pos g S ξ
  have h₁ := normal_eq g S ξ 1
  rw [freeze_one] at h₁
  have hn : Clone.zero (coefficients g S ξ 1) = normal g S ξ 1 :=
    represents g S ξ 1 zero_le_one le_rfl
  rw [covarianceMass,fixedMean,mul_sub,← second_eq g S ξ i ha hb,
    ← first_eq g S ξ i ha,← first_eq g S ξ i hb,← h₁,Clone.fluctuation,hn]
  field_simp

theorem plane_bound : PlaneBound g S := by
  intro η i a b ha hb
  rw [covariance_eq g S η i ha hb,ENNReal.ofReal_mul (factor_pos g S η).le]
  exact (mul_le_mul_right (Path.plane (jump_symm (mask g S)) (represents g S η)
    (normal_cont g S η) (fun q _ _ => normal_pos g S η q) a b (unit i) (axis_norm i))
    _).trans (path g S η ha hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
