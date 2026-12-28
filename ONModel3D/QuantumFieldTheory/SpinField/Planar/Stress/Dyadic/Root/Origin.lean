module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Singleton

/-! Conditional on a grid center falling in the origin cell its physical
offset is uniform there. The intensity is the reciprocal absolute determinant
of the frame that transforms the unit grid to the physical grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation

namespace Frame

variable (L : Frame)

def intensity : ℝ := |(LinearMap.det L.toLinearMap)⁻¹|

theorem intensity_pos : 0 < L.intensity :=
  abs_pos.mpr (inv_ne_zero L.isUnit_det'.ne_zero)

theorem measurable : Measurable L :=
  L.toLinearMap.continuous_on_pi.measurable

theorem map_volume :
    volume.map L = ENNReal.ofReal L.intensity • volume :=
  Real.map_linearMap_volume_pi_eq_smul_volume_pi L.isUnit_det'.ne_zero

variable {L}

theorem Wide.map_cell (h : L.Wide) :
    (offsetLaw.toMeasure.restrict (L ⁻¹' cell)).map L =
      ENNReal.ofReal L.intensity • offsetLaw.toMeasure := by
  have hsub : L ⁻¹' cell ⊆ cell := by
    intro x hx
    simpa only [L.symm_apply_apply] using h (L x) hx
  change ((volume.restrict cell).restrict (L ⁻¹' cell)).map L =
    ENNReal.ofReal L.intensity • volume.restrict cell
  rw [Measure.restrict_restrict (L.measurable measurableSet_cell),Set.inter_eq_left.mpr hsub,
    ← Measure.restrict_map L.measurable measurableSet_cell,L.map_volume,Measure.restrict_smul]

theorem Wide.originLaw (h : L.Wide) :
    Palm offsetLaw.toMeasure (fun ω => L.cellLabels ω 0) L.intensity offsetLaw
      (fun p => L.position p.1 p.2) := by
  classical
  have he : ∀ᵐ ω ∂offsetLaw.toMeasure, L.cellLabels ω 0 =
      if ω ∈ L ⁻¹' cell then {0} else ∅ := by
    have ha : ∀ᵐ ω ∂offsetLaw.toMeasure, ω ∈ cell := ae_restrict_mem measurableSet_cell
    filter_upwards [ha] with ω hω
    exact origin L hω
  refine ⟨h.measurable_hits _,L.intensity_pos,measurable_position L,?_⟩
  rw [counted_singleton 0 (h.measurable_hits _) (L.measurable measurableSet_cell) he
    (measurable_position L)]
  simpa only [position,map_zero,add_zero] using h.map_cell

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
