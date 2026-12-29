module

public import UniqueCFT.Analysis.Modular.Realization
public import Mathlib.Analysis.InnerProductSpace.Abs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! A local observable can be lifted along a magnetic isometry if it
commutes with all compressions of the ambient commutant. The extension
is made on the dense commutant orbit of the ambient vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open UniqueCFT.Modular (Cyclic)
open scoped InnerProductSpace

variable {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (J : E →ₗᵢ[ℂ] H) {M : VonNeumannAlgebra H} {X : E →L[ℂ] E}

def compress (B : H →L[ℂ] H) : E →L[ℂ] E :=
  J.toContinuousLinearMap.adjoint ∘L B ∘L J.toContinuousLinearMap

theorem compress_star (B : H →L[ℂ] H) :
    compress J (star B) = star (compress J B) := by
  simp only [compress, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

theorem compress_inner (B : H →L[ℂ] H) (x y : E) :
    ⟪compress J B x,y⟫_ℂ = ⟪B (J x),J y⟫_ℂ :=
  ContinuousLinearMap.adjoint_inner_left _ _ _

theorem commutant_bound (hc : ∀ B ∈ M.commutant, Commute X (compress J B))
    (B : H →L[ℂ] H) (hB : B ∈ M.commutant) (x : E) :
    ‖B (J (X x))‖ ≤ ‖X‖ * ‖B (J x)‖ := by
  let T := B ∘L J.toContinuousLinearMap
  have h : T.adjoint ∘L T = compress J (star B * B) := by
    dsimp only [T, compress]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.star_eq_adjoint]
    rfl
  have he : Commute T.abs X := by
    rw [ContinuousLinearMap.abs_def, h, CFC.sqrt_eq_cfc]
    exact (hc _ (mul_mem (star_mem hB) hB)).symm.cfc_nnreal _
  change ‖T (X x)‖ ≤ ‖X‖ * ‖T x‖
  rw [← T.norm_abs_apply, ← T.norm_abs_apply x, ← mul_apply_eq_comp, he.eq, mul_apply_eq_comp]
  exact X.le_opNorm _

theorem lift_vacuum {Ω : E} (hΩ : Cyclic M.commutant (J Ω))
    (hc : ∀ B ∈ M.commutant, Commute X (compress J B)) :
    ∃ Y ∈ M, ‖Y‖ ≤ ‖X‖ ∧ Y (J Ω) = J (X Ω) :=
  UniqueCFT.Modular.realize hΩ (norm_nonneg X) (fun B hB => commutant_bound J hc B hB Ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
