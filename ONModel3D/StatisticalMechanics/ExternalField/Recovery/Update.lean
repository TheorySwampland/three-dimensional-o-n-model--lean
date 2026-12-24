module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Barycenter
public import ONModel3D.StatisticalMechanics.Specification
public import Mathlib.MeasureTheory.Measure.Tilted

/-! Updates of a finite region in the homogeneous field, written as
tilts of the zero-field updates. The Gibbs equations then hold for every
continuous observable of the full configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β h : ℝ} {e : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The field factor of the region. -/
def tilt (e : Spin N) (h : ℝ) (Λ : Finset Site) : C(SpinConfiguration N, ℝ) where
  toFun σ := Real.exp (h * ∑ x ∈ Λ, ⟪e.val, (σ x).val⟫_ℝ)
  continuous_toFun := (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x)))).rexp

theorem tilt_apply (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    tilt e h Λ σ = Real.exp (h * ∑ x ∈ Λ, ⟪e.val, (σ x).val⟫_ℝ) := rfl

theorem tilt_pos (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    0 < tilt e h Λ σ := Real.exp_pos _

theorem tilt_fill (e : Spin N) (h : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ) :
    tilt e h Λ (fillRegion Λ σ η) = Real.exp (h * ∑ i, ⟪e.val, (η i).val⟫_ℝ) := by
  rw [tilt_apply,← Finset.sum_coe_sort]
  refine congrArg (fun z => Real.exp (h * z)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [fillRegion,dite_eq_left i.property]

theorem integrable_test (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N, ℝ)) : Integrable F ν.toMeasure :=
  F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem resample_tilt_pos (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration N) : 0 < resample β Λ (tilt e h Λ) σ := by
  rw [← integral_updateLaw]
  exact integral_exp_pos (integrable_test _ (tilt e h Λ))

theorem fieldResample_eq (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e h Λ F σ =
      resample β Λ (F * tilt e h Λ) σ / resample β Λ (tilt e h Λ) σ := by
  simp only [fieldResample,fieldExpectation,resample,ContinuousMap.mul_apply,tilt_fill]

theorem continuous_fieldResample (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) : Continuous (fieldResample β e h Λ F) := by
  simp only [funext (fieldResample_eq β e h Λ F)]
  exact (continuous_resample _ _ _).div (continuous_resample _ _ _)
    fun σ => (resample_tilt_pos β e h Λ σ).ne'

/-- The conditional law of the region in the field. -/
def fieldLaw (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨(updateLaw β Λ σ).toMeasure.tilted fun τ => h * ∑ x ∈ Λ, ⟪e.val, (τ x).val⟫_ℝ,
    isProbabilityMeasure_tilted (integrable_test _ (tilt e h Λ))⟩

theorem integral_fieldLaw (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    (∫ τ, F τ ∂(fieldLaw β e h Λ σ).toMeasure) = fieldResample β e h Λ F σ := by
  rw [fieldResample_eq,← integral_updateLaw,← integral_updateLaw,fieldLaw,
    ProbabilityMeasure.coe_mk,integral_tilted,← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  change (Real.exp _ / ∫ ρ, tilt e h Λ ρ ∂(updateLaw β Λ σ).toMeasure) • F τ =
    F τ * tilt e h Λ τ / _
  rw [smul_eq_mul,tilt_apply]
  ring

theorem continuous_fieldLaw (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) :
    Continuous (fieldLaw β e h Λ) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [integral_fieldLaw]
  exact continuous_fieldResample β e h Λ F

theorem fieldGibbs_iff : IsFieldGibbs β e h ν ↔ ∀ (Λ S : Finset Site) (F : C(Pattern N S, ℝ)),
    (∫ σ, observe F σ ∂ν.toMeasure) =
      ∫ σ, fieldResample β e h Λ (observe F) σ ∂ν.toMeasure := Iff.rfl

/-- The field update preserves every continuous expectation. -/
theorem integral_fieldResample (hν : IsFieldGibbs β e h ν) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, fieldResample β e h Λ F σ ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have hm := PhaseDiagram.measurable_event_of_continuous (continuous_fieldLaw β e h Λ)
  have he : PhaseDiagram.mixture (fieldLaw β e h Λ) hm ν = ν := by
    apply ext_of_observe
    intro S G
    rw [PhaseDiagram.integral_mixture hm ν (observe G).continuous,fieldGibbs_iff.mp hν Λ S G]
    simp only [integral_fieldLaw]
  have hh := PhaseDiagram.integral_mixture hm ν F.continuous
  simp only [integral_fieldLaw,he] at hh
  exact hh.symm

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
