module

public import ONModel3D.StatisticalMechanics.ExternalField.Kernel.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal

/-! Internal rotations carry the field with them, and translations keep it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory
open scoped InnerProductSpace Topology


open PhaseDiagram (rotatePoint rotateConfig rotateLaw)

variable {N : ℕ+} {β : ℝ} {e : Spin N} {h : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem fieldTilt_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (e : Spin N) (h : ℝ)
    (Λ : Finset Site) (σ : SpinConfiguration N) :
    fieldTilt (rotatePoint U e) h Λ (rotateConfig U σ) = fieldTilt e h Λ σ := by
  change Real.exp (h * ∑ x ∈ Λ, ⟪U e.val, U (σ x).val⟫_ℝ) = _
  simp only [U.inner_map_map]
  rfl

theorem fieldResample_rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (β : ℝ) (e : Spin N) (h : ℝ)
    (Λ : Finset Site) (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β (rotatePoint U e) h Λ F (rotateConfig U σ) =
      fieldResample β e h Λ (F.comp ⟨rotateConfig U, (rotateConfig U).continuous⟩) σ := by
  have ht : (fieldTilt (rotatePoint U e) h Λ).comp
      ⟨rotateConfig U, (rotateConfig U).continuous⟩ = fieldTilt e h Λ :=
    ContinuousMap.ext fun τ => fieldTilt_rotate U e h Λ τ
  rw [fieldResample_eq, fieldResample_eq, PhaseDiagram.rotate_resample,
    PhaseDiagram.rotate_resample, ContinuousMap.mul_comp, ht]

theorem IsFieldGibbs.rotate (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hν : IsFieldGibbs β e h ν) :
    IsFieldGibbs β (rotatePoint U e) h (rotateLaw U ν) := by
  rw [isFieldGibbs_iff]
  intro Λ F
  rw [rotateLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (rotateConfig U).measurable.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map (rotateConfig U).measurable.aemeasurable
      (continuous_fieldResample _ _ _ Λ F).aestronglyMeasurable]
  simp only [fieldResample_rotate]
  exact isFieldGibbs_iff.mp hν Λ (F.comp ⟨rotateConfig U, (rotateConfig U).continuous⟩)

theorem fieldTilt_shift (a : Site) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (σ : SpinConfiguration N) :
    fieldTilt e h Λ (shift a σ) = fieldTilt e h (move a Λ) σ := by
  change _ = Real.exp (h * ∑ x ∈ Λ.map _, ⟪e.val, (σ x).val⟫_ℝ)
  rw [Finset.sum_map]
  rfl

theorem fieldResample_shift (a : Site) (β : ℝ) (e : Spin N) (h : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N, ℝ)) (σ : SpinConfiguration N) :
    fieldResample β e h Λ F (shift a σ) =
      fieldResample β e h (move a Λ) (F.comp ⟨_, continuous_shift a⟩) σ := by
  have ht : (fieldTilt e h Λ).comp ⟨_, continuous_shift a⟩ = fieldTilt e h (move a Λ) :=
    ContinuousMap.ext fun τ => fieldTilt_shift a e h Λ τ
  rw [fieldResample_eq, fieldResample_eq, resample_shift, resample_shift,
    ContinuousMap.mul_comp, ht]

theorem IsFieldGibbs.translate (hν : IsFieldGibbs β e h ν) (a : Site) :
    IsFieldGibbs β e h (translate a ν) := by
  rw [isFieldGibbs_iff]
  intro Λ F
  rw [integral_translate a ν F.continuous,
    integral_translate a ν (continuous_fieldResample _ _ _ Λ F)]
  simp only [fieldResample_shift]
  exact isFieldGibbs_iff.mp hν (move a Λ) (F.comp ⟨_, continuous_shift a⟩)

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
