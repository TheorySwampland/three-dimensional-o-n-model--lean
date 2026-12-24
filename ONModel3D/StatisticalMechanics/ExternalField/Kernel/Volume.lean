module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
public import ONModel3D.StatisticalMechanics.Specification
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The conditional law in a homogeneous field is the zero-field update
tilted by the total spin of the region along the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


variable {N : ℕ+} {β : ℝ} {e : Spin N} {h : ℝ} {Λ : Finset Site}

/-- The field factor of the region. -/
def fieldTilt (e : Spin N) (h : ℝ) (Λ : Finset Site) : C(SpinConfiguration N, ℝ) where
  toFun σ := Real.exp (h * ∑ x ∈ Λ, ⟪e.val, (σ x).val⟫_ℝ)
  continuous_toFun := (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.inner (𝕜 := ℝ) (continuous_subtypeVal.comp (continuous_apply x)))).rexp

theorem fieldTilt_pos (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    0 < fieldTilt e h Λ σ := Real.exp_pos _

theorem fieldTilt_fill (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    (η : Pattern N Λ) :
    fieldTilt e h Λ (fillRegion Λ σ η) = Real.exp (h * ∑ i, ⟪e.val, (η i).val⟫_ℝ) := by
  change Real.exp (h * ∑ x ∈ Λ, ⟪e.val, (fillRegion Λ σ η x).val⟫_ℝ) = _
  rw [← Finset.sum_coe_sort Λ (fun x => ⟪e.val, (fillRegion Λ σ η x).val⟫_ℝ)]
  refine congrArg (fun t : ℝ => Real.exp (h * t)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [show fillRegion Λ σ η i.val = η i from dite_eq_left i.property]

/-- Tilt a law by the field factor of the region. -/
def tiltLaw (e : Spin N) (h : ℝ) (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨ν.toMeasure.tilted fun τ => h * ∑ x ∈ Λ, ⟪e.val, (τ x).val⟫_ℝ,
    isProbabilityMeasure_tilted ((fieldTilt e h Λ).continuous.integrable_of_hasCompactSupport
      (.of_compactSpace _))⟩

theorem integral_tiltLaw (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (ν : ProbabilityMeasure (SpinConfiguration N)) (F : SpinConfiguration N → ℝ) :
    (∫ τ, F τ ∂(tiltLaw e h Λ ν).toMeasure) =
      (∫ τ, F τ * fieldTilt e h Λ τ ∂ν.toMeasure) / ∫ τ, fieldTilt e h Λ τ ∂ν.toMeasure := by
  rw [tiltLaw, ProbabilityMeasure.coe_mk, integral_tilted, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  change (fieldTilt e h Λ τ / _) • F τ = F τ * fieldTilt e h Λ τ / _
  rw [smul_eq_mul, div_mul_eq_mul_div, mul_comm]
  rfl

/-- The finite-volume law in the field. The vectors `b` enter the energy and `σ`
extends the pattern. -/
def fieldVolume (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (b : Site → SpinSpace N)
    (σ : SpinConfiguration N) : ProbabilityMeasure (SpinConfiguration N) :=
  tiltLaw e h Λ (volumeLaw β Λ b σ)

theorem integral_fieldVolume (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (b : Site → SpinSpace N) (σ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(fieldVolume β e h Λ b σ).toMeasure) =
      fieldExpectation β e h Λ b fun η => F (fillRegion Λ σ η) := by
  have h₁ := integral_volumeLaw β Λ b σ (F * fieldTilt e h Λ)
  have h₂ := integral_volumeLaw β Λ b σ (fieldTilt e h Λ)
  simp only [ContinuousMap.mul_apply, fieldTilt_fill] at h₁ h₂
  dsimp only [fieldExpectation]
  rw [fieldVolume, integral_tiltLaw, h₁, h₂]

/-- Update a region against the actual exterior spins in the field. -/
def fieldUpdate (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N) :
    ProbabilityMeasure (SpinConfiguration N) :=
  fieldVolume β e h Λ (fun x => (σ x).val) σ

theorem integral_fieldUpdate (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(fieldUpdate β e h Λ σ).toMeasure) = fieldResample β e h Λ F σ :=
  integral_fieldVolume _ _ _ _ _ _ _

theorem fieldResample_eq (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e h Λ F σ =
      resample β Λ (F * fieldTilt e h Λ) σ / resample β Λ (fieldTilt e h Λ) σ := by
  simp only [fieldResample, fieldExpectation, resample, ContinuousMap.mul_apply, fieldTilt_fill]

theorem resample_pos {F : C(SpinConfiguration N, ℝ)} (hf : ∀ σ, 0 < F σ)
    (σ : SpinConfiguration N) : 0 < resample β Λ F σ := by
  rw [← integral_updateLaw]
  refine (integral_pos_iff_support_of_nonneg (fun τ => (hf τ).le)
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))).mpr ?_
  rw [Function.support_eq_univ fun τ => (hf τ).ne', measure_univ]
  exact zero_lt_one

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
