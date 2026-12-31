module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Gain
public import UniqueCFT.Conformal.Modular.Limit.Interior

/-! Adjoining the sector projection on the tested side of the cut
amounts precisely to restricting opposite preparations to those
commuting with that projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open UniqueCFT.Modular (coreCommutant mem_coreCommutant)
open ContinuousLinearMap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : VonNeumannAlgebra H) (K : Submodule ℂ H) [K.HasOrthogonalProjection]

def restrict : VonNeumannAlgebra H :=
  coreCommutant (A.commutant.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ {K.starProjection})

theorem restrict_le : A ≤ restrict A K := by
  intro B hB
  refine mem_coreCommutant.mpr fun Y hY => ?_
  exact (VonNeumannAlgebra.mem_commutant_iff.mp (show Y ∈ A.commutant from hY.1) _ hB).symm

theorem projection : K.starProjection ∈ restrict A K := by
  refine mem_coreCommutant.mpr fun Y hY => ?_
  have he : Y ∈ StarSubalgebra.centralizer ℂ {K.starProjection} := hY.2
  exact ((StarSubalgebra.mem_centralizer_iff ℂ).mp he _ (Set.mem_singleton _)).1.symm

theorem restrict_iff {Y : H →L[ℂ] H} : Y ∈ (restrict A K).commutant ↔
    Y ∈ A.commutant ∧ K.starProjection * Y = Y * K.starProjection := by
  constructor
  · intro h
    have he := VonNeumannAlgebra.mem_commutant_iff.mp h
    exact ⟨VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB =>
      he _ (restrict_le A K hB),he _ (projection A K)⟩
  rintro ⟨hy,h⟩
  have hm : Y ∈ StarSubalgebra.centralizer ℂ {K.starProjection} := by
    refine (StarSubalgebra.mem_centralizer_iff ℂ).mpr ?_
    rintro _ rfl
    have hs : IsStarProjection K.starProjection := isStarProjection_starProjection
    rw [hs.isSelfAdjoint.star_eq]
    exact ⟨h,h⟩
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun B hB =>
    (mem_coreCommutant.mp (show B ∈ coreCommutant
      (A.commutant.toStarSubalgebra ⊓ StarSubalgebra.centralizer ℂ {K.starProjection}) from hB)
      Y ⟨hy,hm⟩).symm

theorem preserves : Preserves (restrict A K) K := by
  intro Y hY v hv
  rw [← Submodule.starProjection_eq_self_iff,← mul_apply_eq_comp,((restrict_iff A K).mp hY).2,
    mul_apply_eq_comp,Submodule.starProjection_eq_self_iff.mpr hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
