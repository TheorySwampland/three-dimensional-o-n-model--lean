module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Average
import Mathlib.MeasureTheory.Function.L2Space

/-! Time averaging preserves self-adjointness and intertwining. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {C : ℂ → E →L[ℂ] E} {Ω : E}
    {χ : ℝ → ℝ} (h : Clock C Ω) (hχ : Continuous χ) (hc : HasCompactSupport χ)

theorem average_self {B : E →L[ℂ] E} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (average h hχ hc B) := by
  have hstar (s : ℝ) : star (C (s : ℂ)) = C (-(s : ℂ)) := by
    simpa only [Complex.conj_ofReal] using (h.adjoint (z := (s : ℂ)) (by simp)).symm
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪average h hχ hc B x,y⟫_ℂ = ⟪x,average h hχ hc B y⟫_ℂ
  rw [average_apply h hχ hc B x,average_apply h hχ hc B y,← inner_conj_symm,
    ← integral_inner (average_integrable h hχ hc B x),← integral_conj,
    ← integral_inner (average_integrable h hχ hc B y)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have he : IsSelfAdjoint (C (t : ℂ) * B * C (-(t : ℂ))) := by
    have hstar' : star (C (-(t : ℂ))) = C (t : ℂ) := by
      simpa only [Complex.ofReal_neg,neg_neg] using hstar (-t)
    rw [IsSelfAdjoint,star_mul,star_mul,hstar',hstar,hB.star_eq]
    simp only [mul_assoc]
  have hi := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp he).apply_clm x y
  change conj ⟪y,χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x⟫_ℂ =
    ⟪x,χ t • (C (t : ℂ) * B * C (-(t : ℂ))) y⟫_ℂ
  rw [inner_conj_symm]
  simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,hi]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {D : ℂ → F →L[ℂ] F} {Ω' : F}

theorem average_move (h' : Clock D Ω') (B : E →L[ℂ] E) (A : F →L[ℂ] F)
    (j : E →ₗᵢ[ℂ] F) (hj : ∀ t : ℝ, ∀ x, j (C (t : ℂ) x) = D (t : ℂ) (j x))
    (hB : ∀ x, j (B x) = A (j x)) (x : E) :
    j (average h hχ hc B x) = average h' hχ hc A (j x) := by
  change j.toContinuousLinearMap (average h hχ hc B x) = _
  rw [average_apply,average_apply,← j.toContinuousLinearMap.integral_comp_comm
    (average_integrable h hχ hc B x)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  change j.toContinuousLinearMap (χ t • (C (t : ℂ) * B * C (-(t : ℂ))) x) =
    χ t • (D (t : ℂ) * A * D (-(t : ℂ))) (j x)
  rw [show ∀ v : E, j.toContinuousLinearMap (χ t • v) = χ t • j v from
    fun v => (j.toContinuousLinearMap.restrictScalars ℝ).map_smul _ v]
  simp only [mul_apply_eq_comp,← Complex.ofReal_neg,hj,hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
