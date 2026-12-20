module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Slice

/-! Translate the squared planar radius by the squared transverse norm
and put the total radius on the outside of the two integrations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set
open scoped ENNReal

variable {N : ℕ+} {i j : Fin N} {A : Set (Spin N)}

def radialSection (i j : Fin N) (A : Set (Spin N)) (x : Transverse i j) (z : Circle) : Set ℝ :=
  {b | assemble i j x (planePolar (z,b)) ∈ spinCone A}

theorem slice_measurable (h : i ≠ j) (ha : MeasurableSet A) (z : Circle) :
    MeasurableSet {p : Transverse i j × ℝ | p.1 ∈ coneSlice i j A z p.2} := by
  have hc : Continuous (fun p : Transverse i j × ℝ => conePoint i j p.1 z p.2) :=
    (continuous_assemble h).comp (continuous_fst.prodMk
      ((Complex.continuous_ofReal.comp
        (continuous_snd.sub (continuous_fst.norm.pow 2)).sqrt).mul continuous_const))
  exact (measurableSet_lt (measurable_fst.norm.pow_const 2) measurable_snd).inter
    (hc.measurable (measurableSet_spinCone ha))

theorem translate_radius (h : i ≠ j) (ha : MeasurableSet A) (x : Transverse i j) (z : Circle) :
    volume.restrict (Ioi (0 : ℝ)) (radialSection i j A x z) =
      volume {T : ℝ | x ∈ coneSlice i j A z T} := by
  have hm : MeasurableSet {T : ℝ | x ∈ coneSlice i j A z T} :=
    (measurable_const.prodMk measurable_id) (slice_measurable h ha z)
  rw [Measure.restrict_apply' measurableSet_Ioi,← (measurePreserving_add_left
    (volume : Measure ℝ) (‖x‖^2)).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext b
  simp only [radialSection,mem_inter_iff,mem_ofPred_eq,mem_Ioi,mem_preimage,coneSlice,
    conePoint,planePolar,lt_add_iff_pos_right,add_sub_cancel_left]
  exact and_comm

def radialMass (d : ℕ) : ℝ≥0∞ := ∫⁻ T, radialScale d T

theorem integral_radialSection (h : i ≠ j) (ha : MeasurableSet A) (z : Circle) :
    (∫⁻ x, volume.restrict (Ioi (0 : ℝ)) (radialSection i j A x z)) =
      radialMass (Module.finrank ℝ (Transverse i j)) * discVolume i j (phaseEvent h A z) := by
  have he :=
    (Measure.prod_apply (μ := volume) (ν := volume) (slice_measurable h ha z)).symm.trans
      (Measure.prod_apply_symm (slice_measurable h ha z))
  change (∫⁻ x, volume {T : ℝ | x ∈ coneSlice i j A z T}) =
    ∫⁻ T, volume (coneSlice i j A z T) at he
  simp_rw [translate_radius h ha]
  rw [he]
  simp_rw [volume_coneSlice h A z]
  exact lintegral_mul_const _ (measurable_radialScale _)

theorem measurable_radialSection (h : i ≠ j) (ha : MeasurableSet A) :
    Measurable (fun p : Transverse i j × Circle =>
      volume.restrict (Ioi (0 : ℝ)) (radialSection i j A p.1 p.2)) := by
  have hc : Continuous (fun p : (Transverse i j × Circle) × ℝ =>
      assemble i j p.1.1 (planePolar (p.1.2,p.2))) :=
    (continuous_assemble h).comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_planePolar.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  exact measurable_measure_prodMk_left (hc.measurable (measurableSet_spinCone ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
