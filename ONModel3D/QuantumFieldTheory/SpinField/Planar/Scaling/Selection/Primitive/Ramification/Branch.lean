module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Parameter
public import UniqueCFT.Analysis.Rigidity.Arc.LocalBranch

/-! A branch in a finite extension of the one-variable field.
Localizing the integral closure at a point above the parameter
origin gives a discrete valuation ring with residue field ℂ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open PowerSeries IsLocalRing
open UniqueCFT.Rigidity.Approx (maximal_iff)

variable {B : Type} [CommRing B] [Algebra ℂ B] [Algebra (PowerSeries ℂ) B]
    [IsScalarTower ℂ (PowerSeries ℂ) B] [Algebra.IsIntegral (PowerSeries ℂ) B]

private theorem constants (Q : Ideal B) [Q.IsMaximal]
    (he : Q.under (PowerSeries ℂ) = maximalIdeal (PowerSeries ℂ)) :
    ∀ x : Localization.AtPrime Q, ∃ c : ℂ,
      x - algebraMap ℂ (Localization.AtPrime Q) c ∈ maximalIdeal (Localization.AtPrime Q) := by
  let S := PowerSeries ℂ
  have hc : (algebraMap B Q.ResidueField).comp (algebraMap S B) =
      (algebraMap ℂ Q.ResidueField).comp constantCoeff := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply,RingHom.comp_apply,IsScalarTower.algebraMap_apply ℂ B Q.ResidueField,
      IsScalarTower.algebraMap_apply ℂ S B,← sub_eq_zero,← map_sub,← map_sub,
      Ideal.algebraMap_residueField_eq_zero]
    change p - algebraMap ℂ S (constantCoeff p) ∈ Q.under S
    rw [he,UniqueCFT.Rigidity.Approx.maximal_iff]
    change constantCoeff (p - C (constantCoeff p)) = 0
    rw [map_sub,constantCoeff_C,sub_self]
  have : Algebra.IsIntegral ℂ Q.ResidueField := by
    constructor
    intro y
    obtain ⟨b,rfl⟩ := Q.algebraMap_residueField_surjective y
    obtain ⟨p,hp,hz⟩ := Algebra.IsIntegral.isIntegral (R := S) b
    refine ⟨p.map constantCoeff,hp.map _,?_⟩
    rw [Polynomial.eval₂_map,← hc,← Polynomial.hom_eval₂,hz,map_zero]
  intro x
  obtain ⟨c,h⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := ℂ) (K := Q.ResidueField)).surjective (residue _ x)
  refine ⟨c,?_⟩
  rw [← residue_eq_zero_iff,map_sub,sub_eq_zero]
  rw [IsScalarTower.algebraMap_apply ℂ (Localization.AtPrime Q) Q.ResidueField] at h
  exact h.symm

theorem branch [IsDedekindDomain B]
    (hi : Function.Injective (algebraMap (PowerSeries ℂ) B)) :
    ∃ e > 0, ∃ φ : B →ₐ[ℂ] PowerSeries ℂ, Function.Injective φ ∧
      φ (algebraMap (PowerSeries ℂ) B X) = X^e := by
  let S := PowerSeries ℂ
  obtain ⟨Q,hQ,he⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (maximalIdeal S)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hm : algebraMap S B X ∈ Q := by
    change X ∈ Q.under S
    rw [he,UniqueCFT.Rigidity.Approx.maximal_iff]
    exact constantCoeff_X
  have hne : algebraMap S B X ≠ 0 := (map_ne_zero_iff _ hi).mpr X_ne_zero
  have hq : Q ≠ ⊥ := Q.ne_bot_iff.mpr ⟨_,hm,hne⟩
  let D := Localization.AtPrime Q
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hq D
  let u := IsScalarTower.toAlgHom ℂ B D
  have hu : Function.Injective u := IsLocalization.injective D Q.primeCompl_le_nonZeroDivisors
  obtain ⟨ψ,hψ,hj⟩ := Probe.parameter (constants Q he)
  have hl : ¬ IsUnit (u (algebraMap S B X)) :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff D Q _).mpr hm
  obtain ⟨e,he',τ,ht,h⟩ := parameter_power
    ((map_ne_zero_iff ψ hj).mpr ((map_ne_zero_iff u hu).mpr hne))
    (fun hz => hl (isUnit_of_map_unit ψ _ hz))
  exact ⟨e,he',τ.comp (ψ.comp u),ht.comp (hj.comp hu),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
