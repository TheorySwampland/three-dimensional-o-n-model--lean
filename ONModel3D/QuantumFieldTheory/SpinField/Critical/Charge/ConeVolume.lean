module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ConeIntegration

/-! Factor the solid angle by Fubini. The total-radius integral and the
planar area constant are independent of the spherical event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set StatisticalMechanics.PhaseDiagram
open scoped Pointwise ENNReal

variable {N : ℕ+} {i j : Fin N} {A : Set (Spin N)}

instance (i j : Fin N) : IsFiniteMeasure (discVolume i j) where
  measure_univ_lt_top := by rw [volume_disc]; exact measure_closedBall_lt_top

theorem planar_section (h : i ≠ j) (ha : MeasurableSet A) (x : Transverse i j) :
    volume {y : ℂ | assemble i j x y ∈ spinCone A} = planeScale *
      ∫⁻ z, volume.restrict (Ioi (0 : ℝ)) (radialSection i j A x z) ∂XY.uniform := by
  have hm : MeasurableSet {y : ℂ | assemble i j x y ∈ spinCone A} :=
    ((continuous_assemble h).comp (continuous_const.prodMk continuous_id)).measurable
      (measurableSet_spinCone ha)
  rw [planeVolume,smul_apply,smul_eq_mul,Measure.map_apply continuous_planePolar.measurable hm,
    Measure.prod_apply (continuous_planePolar.measurable hm)]
  rfl

theorem volume_spinCone (h : i ≠ j) (ha : MeasurableSet A) :
    volume (spinCone A) =
      (planeScale * radialMass (Module.finrank ℝ (Transverse i j))) *
        ((discVolume i j).prod XY.uniform) (joinSpin h ⁻¹' A) := by
  have hm := (continuous_assemble h).measurable (measurableSet_spinCone ha)
  have hr : Measurable (Function.uncurry (fun x z =>
      volume.restrict (Ioi (0 : ℝ)) (radialSection i j A x z))) :=
    measurable_radialSection h ha
  have ha' := (continuous_joinSpin h).measurable ha
  have hp : Measurable (fun z => discVolume i j (phaseEvent h A z)) :=
    measurable_measure_prodMk_right ha'
  rw [← (assemble_preserving h).measure_preimage (measurableSet_spinCone ha).nullMeasurableSet,
    Measure.prod_apply hm]
  change (∫⁻ x, volume {y : ℂ | assemble i j x y ∈ spinCone A}) = _
  simp_rw [planar_section h ha]
  rw [lintegral_const_mul _ hr.lintegral_prod_right,lintegral_lintegral_swap hr.aemeasurable]
  simp_rw [integral_radialSection h ha]
  rw [lintegral_const_mul _ hp,Measure.prod_apply_symm ha',mul_assoc]
  rfl

theorem discVolume_eq_smul (i j : Fin N) :
    discVolume i j = volume (Metric.closedBall (0 : Transverse i j) 1) • discLaw i j := by
  rw [discLaw,smul_smul,ENNReal.mul_inv_cancel
    (Metric.measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne,one_smul]

theorem sphereLaw_proportional (h : i ≠ j) :
    ∃ c : ℝ≥0∞, ∀ A : Set (Spin N), MeasurableSet A →
      sphereLaw N A = c * ((discLaw i j).prod XY.uniform) (joinSpin h ⁻¹' A) := by
  let σ := (volume : Measure (SpinSpace N)).toSphere
  let D := volume (Metric.closedBall (0 : Transverse i j) 1)
  let r := radialMass (Module.finrank ℝ (Transverse i j))
  refine ⟨(σ univ)⁻¹ * Module.finrank ℝ (SpinSpace N) * (planeScale * r) * D,?_⟩
  intro A ha
  rw [sphereLaw,smul_apply,smul_eq_mul,Measure.toSphere_apply' _ ha]
  change (σ univ)⁻¹ * (Module.finrank ℝ (SpinSpace N) * volume (spinCone A)) = _
  rw [volume_spinCone h ha,discVolume_eq_smul,Measure.prod_smul_left,smul_apply,smul_eq_mul]
  simp only [r,D,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
