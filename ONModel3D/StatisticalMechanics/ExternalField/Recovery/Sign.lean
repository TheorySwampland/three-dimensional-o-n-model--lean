module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.SignDLR
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Preserve

/-! Resampling the signs along an axis orthogonal to the field keeps a
Gibbs law in the field. Replacing them by the positive-boundary signs
therefore stays within a surface cost and gives another such law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e u : Spin N} {Λ : Finset Site}
  {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem tilt_projection (hu : ⟪e.val,u.val⟫_ℝ = 0) (h : ℝ) (Λ : Finset Site)
    {σ τ : SpinConfiguration N}
    (he : projection u σ = projection u τ) :
    tilt e h Λ σ = tilt e h Λ τ := by
  refine congrArg (fun z => Real.exp (h * z)) (Finset.sum_congr rfl fun x _ => ?_)
  have hx : Sign.foot u (σ x) = Sign.foot u (τ x) := congrFun he x
  have hs := congrArg (fun v => ⟪e.val,v⟫_ℝ) hx
  simpa only [Sign.foot,inner_sub_right,real_inner_smul_right,hu,mul_zero,sub_zero] using hs

theorem fieldResample_update (hu : ⟪e.val,u.val⟫_ℝ = 0) (β h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e h Λ ⟨update u β Λ F,continuous_update u β Λ F.continuous⟩ σ =
      fieldResample β e h Λ F σ := by
  rw [fieldResample_eq,fieldResample_eq,← resample_update u β Λ (F * tilt e h Λ) σ]
  congr 2
  ext τ
  simp only [ContinuousMap.mul_apply,ContinuousMap.coe_mk,update,Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [tilt_projection hu h Λ (projection_assign u τ b)]
  ring

theorem integral_sign_update (hμ : IsFieldGibbs β e h μ) (hu : ⟪e.val,u.val⟫_ℝ = 0)
    (Λ : Finset Site) {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, update u β Λ F σ ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  have h1 := integral_fieldResample hμ Λ ⟨update u β Λ F,continuous_update u β Λ hc⟩
  have h2 := integral_fieldResample hμ Λ ⟨F,hc⟩
  refine h1.symm.trans (Eq.trans ?_ h2)
  exact integral_congr_ae (Eventually.of_forall fun σ =>
    fieldResample_update hu β h Λ ⟨F,hc⟩ σ)

theorem replacement_surface (hβ : 0 ≤ β) (hμ : IsFieldGibbs β e h μ)
    (hu : ⟪e.val,u.val⟫_ℝ = 0) : SurfaceBound (replacement u hβ μ) μ := by
  refine ⟨248 * |β|,fun r F hc hp hd => ?_⟩
  rw [integral_replacement u hβ μ hc,← integral_sign_update hμ hu (box (r+1)) hc,
    ← integral_const_mul]
  exact integral_mono (integrable_reading u hβ μ hc)
    (((continuous_update u β _ hc).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _)
    (fun σ => limit_le_surface u hβ σ r hc hp hd)

theorem fieldGibbs_replacement (hβ : 0 ≤ β) (ht : IsTranslationInvariant μ)
    (hμ : IsFieldGibbs β e h μ) (hu : ⟪e.val,u.val⟫_ℝ = 0) :
    IsFieldGibbs β e h (replacement u hβ μ) :=
  fieldGibbs_of_surface (replacement_surface hβ hμ hu) (stationary u hβ ht) hμ

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
