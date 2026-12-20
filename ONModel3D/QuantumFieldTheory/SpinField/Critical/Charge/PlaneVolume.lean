module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Radius

/-! Polar coordinates for planar Lebesgue measure with independent
uniform phase and squared radius. The area constant cancels after
normalizing the solid angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set StatisticalMechanics.PhaseDiagram
open scoped ENNReal

def radialPair (p : Spin 2 × Ioi (0 : ℝ)) : SpinSpace 2 := p.2.val • p.1.val

theorem continuous_radialPair : Continuous radialPair := by unfold radialPair; fun_prop

theorem map_radialPair :
    (((volume : Measure (SpinSpace 2)).toSphere).prod (Measure.volumeIoiPow 1)).map radialPair =
      volume := by
  have hp := (volume : Measure (SpinSpace 2)).measurePreserving_homeomorphUnitSphereProd
  have hm : Module.finrank ℝ (SpinSpace 2) - 1 = 1 := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1
    rw [finrank_euclideanSpace,Fintype.card_fin]
  rw [hm] at hp
  have he : radialPair ∘ homeomorphUnitSphereProd (SpinSpace 2) = Subtype.val := by
    ext1 x
    simp only [radialPair,Function.comp_apply,homeomorphUnitSphereProd_apply_fst_coe,
      homeomorphUnitSphereProd_apply_snd_coe,smul_inv_smul₀ (norm_ne_zero_iff.mpr x.property)]
  rw [← hp.map_eq,Measure.map_map continuous_radialPair.measurable hp.measurable,he,
    map_comap_subtypeVal (measurableSet_singleton _).compl]
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  simp

def planePolar (p : Circle × ℝ) : ℂ := (Real.sqrt p.2 : ℂ) * p.1.val

theorem continuous_planePolar : Continuous planePolar := by unfold planePolar; fun_prop

def planeScale : ℝ≥0∞ := (volume : Measure (SpinSpace 2)).toSphere univ * 2⁻¹

theorem planeVolume :
    (volume : Measure ℂ) =
      planeScale • (XY.uniform.prod (volume.restrict (Ioi (0 : ℝ)))).map planePolar := by
  let σ := (volume : Measure (SpinSpace 2)).toSphere
  have hσ : σ = σ univ • sphereLaw 2 := by
    change σ = σ univ • (σ univ)⁻¹ • σ
    rw [smul_smul,ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _),one_smul]
  have he : XY.complexCoord ∘ radialPair = planePolar ∘ Prod.map XY.point squaredRadius := by
    ext1 p
    simp only [Function.comp_apply,radialPair,map_smul,planePolar,Prod.map_fst,Prod.map_snd,
      squaredRadius,Real.sqrt_sq (le_of_lt p.2.property),Complex.real_smul]
    rfl
  have hp : (σ.prod (Measure.volumeIoiPow 1)).map (XY.complexCoord ∘ radialPair) = volume := by
    rw [← Measure.map_map XY.complexCoord.continuous.measurable continuous_radialPair.measurable]
    unfold σ
    rw [map_radialPair,XY.complexCoord.measurePreserving.map_eq]
  have hm : Measurable (Prod.map XY.point squaredRadius) :=
    XY.point.measurable.prodMap measurable_squaredRadius
  rw [← hp,hσ,Measure.prod_smul_left,Measure.map_smul _ (by
    exact (XY.complexCoord.continuous.comp continuous_radialPair).measurable.aemeasurable),he,
    ← Measure.map_map continuous_planePolar.measurable hm,
    ← Measure.map_prod_map _ _ XY.point.measurable measurable_squaredRadius,
    XY.point_preserving.map_eq,map_squaredRadius,Measure.prod_smul_right,
    Measure.map_smul _ continuous_planePolar.measurable.aemeasurable,smul_smul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
