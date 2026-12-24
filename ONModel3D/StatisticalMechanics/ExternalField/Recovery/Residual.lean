module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Residual

/-! The residual of an update in the field has mean zero against every
function of the exterior, as in Critical.Replacement.Residual for the
zero-field specification. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.Critical.Replacement (window)
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {Λ S : Finset Site}

theorem fieldResample_congr {F G : C(SpinConfiguration N, ℝ)} {σ : SpinConfiguration N}
    (he : ∀ η, F (fillRegion Λ σ η) = G (fillRegion Λ σ η)) :
    fieldResample β e h Λ F σ = fieldResample β e h Λ G σ := by
  simp only [fieldResample,he]

theorem fieldResample_fill (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    fieldResample β e h Λ F (fillRegion Λ σ η) = fieldResample β e h Λ F σ := by
  simp only [fieldResample_eq,resample_fill]

theorem tilt_shift (e : Spin N) (h : ℝ) (Λ : Finset Site) (a : Site) :
    (tilt e h Λ).comp ⟨_,continuous_shift a⟩ = tilt e h (move a Λ) := by
  ext σ
  change Real.exp _ = Real.exp _
  rw [move,Finset.sum_map]
  rfl

theorem fieldResample_shift (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (a : Site) (σ : SpinConfiguration N) :
    fieldResample β e h Λ F (shift a σ) =
      fieldResample β e h (move a Λ) (F.comp ⟨_,continuous_shift a⟩) σ := by
  rw [fieldResample_eq,fieldResample_eq,resample_shift,resample_shift,tilt_shift]
  congr 2
  rw [← tilt_shift]
  rfl

/-- An exterior factor does not change the mean zero property. -/
theorem fieldResample_centered (F G : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N)
    (hG : ∀ η, G (fillRegion Λ σ η) = G σ) :
    fieldResample β e h Λ
      ((F - ⟨_,continuous_fieldResample β e h Λ F⟩) * G) σ = 0 := by
  let c := fieldResample β e h Λ F σ
  have he : fieldResample β e h Λ ((F - ⟨_,continuous_fieldResample β e h Λ F⟩) * G) σ =
      fieldResample β e h Λ (G σ • (F - c • (1 : C(SpinConfiguration N, ℝ)))) σ := by
    apply fieldResample_congr
    intro η
    simp only [ContinuousMap.mul_apply,ContinuousMap.sub_apply,ContinuousMap.coe_mk,
      fieldResample_fill,hG,ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,
      mul_one,c]
    ring
  rw [he,← integral_fieldLaw]
  simp only [ContinuousMap.smul_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
    smul_eq_mul,mul_one]
  rw [integral_const_mul,integral_sub (integrable_test _ F) (integrable_const c),
    integral_fieldLaw]
  simp [c]

def residual (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (F : C(Pattern N S,ℝ)) :
    C(SpinConfiguration N,ℝ) :=
  observe F - ⟨_,continuous_fieldResample β e h Λ (observe F)⟩

theorem residual_depends (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(Pattern N S,ℝ)) : DependsOn (residual β e h Λ F) (window Λ S : Set Site) := by
  intro σ τ hs
  have he : ∀ i ∈ neighborhood Λ, σ i = τ i := fun i hi => hs i (Finset.mem_union_left _ hi)
  have hg : ∀ i ∈ S, σ i = τ i := fun i hi => hs i (Finset.mem_union_right _ hi)
  have hf : observe F σ = observe F τ := congrArg F (funext fun i => hg i i.property)
  have ht (η : Pattern N Λ) :
      observe F (fillRegion Λ σ η) = observe F (fillRegion Λ τ η) := by
    apply congrArg F
    funext i
    simp only [fillRegion,hg i i.property]
  simp only [residual,ContinuousMap.sub_apply,ContinuousMap.coe_mk,hf,fieldResample,
    fieldExpectation,finiteExpectation,weight_eq_of_neighborhood he,ht]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
