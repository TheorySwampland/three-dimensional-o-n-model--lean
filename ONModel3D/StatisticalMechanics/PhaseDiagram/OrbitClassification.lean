module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Isotropic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Classification

/-! One reference phase suffices to check purity and invariance under the
stabilizer of the mean once the invariant Gibbs law is unique. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν μ ρ : ProbabilityMeasure (SpinConfiguration N)}

theorem StabilizerInvariant.identify (hs : StabilizerInvariant ν)
    (U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (he : magnetization (rotateLaw U ν) = magnetization (rotateLaw V ν)) :
    rotateLaw U ν = rotateLaw V ν := by
  rw [magnetization_rotate,magnetization_rotate] at he
  apply rotateLaw_injective V.symm
  rw [rotateLaw_symm,rotateLaw_trans]
  exact hs _ (by rw [LinearIsometryEquiv.trans_apply,he,V.symm_apply_apply])

theorem uniqueIsotropic_of_classification
    (h : ∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) : UniqueIsotropic N β := by
  obtain ⟨hl,hu,_⟩ := (classification_iff N β).mp h
  obtain ⟨ν,hν⟩ := exists_ergodic_gibbs N β
  apply (uniqueIsotropic_iff_orbit hν).mpr
  intro μ hμ
  let U := (ℝ ∙ (magnetization ν - magnetization μ))ᗮ.reflection
  refine ⟨U,hu _ _ (ergodic_rotate U hν) hμ ?_⟩
  exact (magnetization_rotate U ν).trans
    (Submodule.reflection_sub ((hl _ hν).trans (hl _ hμ).symm))

theorem classification_iff_reference (hν : IsErgodicGibbsState β ν) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔
    UniqueIsotropic N β ∧ StabilizerInvariant ν ∧ IsPureGibbsState β ν := by
  constructor
  · intro hc
    obtain ⟨_,hu,hp⟩ := (classification_iff N β).mp hc
    exact ⟨uniqueIsotropic_of_classification hc,fun U hU =>
      hu _ _ (ergodic_rotate U hν) hν ((magnetization_rotate U ν).trans hU),hp ν hν⟩
  · rintro ⟨hu,hs,hp⟩
    refine (classification_iff N β).mpr ⟨fun _ he => hu.length he,?_,?_⟩
    · intro μ ρ hμ hρ he
      obtain ⟨U,rfl⟩ := hu.orbit hμ hν
      obtain ⟨V,rfl⟩ := hu.orbit hρ hν
      exact hs.identify U V he
    · intro μ hμ
      obtain ⟨U,rfl⟩ := hu.orbit hμ hν
      exact pure_rotate U hp

theorem classification_iff_isotropic (N : ℕ+) (β : ℝ) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔
    UniqueIsotropic N β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν ∧ StabilizerInvariant ν ∧ IsPureGibbsState β ν := by
  constructor
  · intro hc
    obtain ⟨ν,hν⟩ := exists_ergodic_gibbs N β
    obtain ⟨hu,hs,hp⟩ := (classification_iff_reference hν).mp hc
    exact ⟨hu,ν,hν.2.1,hs,hp⟩
  · rintro ⟨hu,ν,ht,hs,hp⟩
    exact (classification_iff_reference (ergodic_of_pure ht hp)).mpr ⟨hu,hs,hp⟩

theorem classification_iff_unique_isotropic_of_pure (hν : IsErgodicGibbsState β ν)
    (hp : IsPureGibbsState β ν) (hi : StabilizerInvariant ν) :
    (∃ phase : MagnetizationSphere N β → ProbabilityMeasure (SpinConfiguration N),
      ClassifiesPhases β phase) ↔ UniqueIsotropic N β := by
  rw [classification_iff_reference hν]
  exact ⟨And.left,fun hu => ⟨hu,hi,hp⟩⟩


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
