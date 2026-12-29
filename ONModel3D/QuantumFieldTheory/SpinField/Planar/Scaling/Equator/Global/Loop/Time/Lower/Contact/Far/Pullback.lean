module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! Compression along an isometry is contractive. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem pull_norm (W : H →ₗᵢ[ℂ] F) (Y : F →L[ℂ] F) : ‖Light.Recover.pullback W Y‖ ≤ ‖Y‖ := by
  have hw : ‖W.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖W x‖ ≤ 1*‖x‖
    rw [W.norm_map,one_mul]
  have hwa : ‖W.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rwa [ContinuousLinearMap.adjoint.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Y) fun x => ?_
  change ‖W.toContinuousLinearMap.adjoint (Y (W x))‖ ≤ ‖Y‖*‖x‖
  calc
    _ ≤ ‖W.toContinuousLinearMap.adjoint‖ * ‖Y (W x)‖ := W.toContinuousLinearMap.adjoint.le_opNorm _
    _ ≤ 1 * ‖Y (W x)‖ := mul_le_mul_of_nonneg_right hwa (norm_nonneg _)
    _ ≤ _ := by simpa only [one_mul,W.norm_map] using Y.le_opNorm (W x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
