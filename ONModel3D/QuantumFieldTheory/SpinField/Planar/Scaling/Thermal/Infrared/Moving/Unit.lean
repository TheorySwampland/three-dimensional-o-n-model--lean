module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Unit.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Orbit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Adjustment

/-! Scale a fixed thermal row without changing the limiting field or the axial normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Critical.Interaction MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open NonGaussian StatisticalMechanics.PhaseDiagram

variable {S : LatticeFamily} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {Y : FieldLaw 2} {Δ : ℝ}

private theorem mesh_eq (r t : Spacing) :
    scaledMesh r t = Reheat.zoomMesh r.val r.property t := by
  apply Subtype.ext
  exact div_eq_inv_mul _ _

private theorem unit_eq (Δ : ℝ) (r t : Spacing) :
    scaledUnit Δ r t = Reheat.zoomUnit t (Real.rpow_pos_of_pos r.property (-2*Δ)) := by
  apply Subtype.ext
  simp only [scaledUnit, Reheat.zoomUnit]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul r.property.le, ← Real.rpow_neg r.property.le]
  congr 2
  ring

theorem scale (h : Reheat.Realization S b a z Y) (hS : IsRawField S)
    (hs : Scales Y Δ) (r : Spacing) :
    Reheat.Realization S b (scaledMesh r ∘ a) (scaledUnit Δ r ∘ z) Y := by
  have hv := Reheat.zoomMesh_vanishing h.fine r.property
  have hg := Real.rpow_pos_of_pos r.property (-2*Δ)
  simp only [Function.comp_def, mesh_eq, unit_eq]
  refine ⟨hv, ?_, ?_, ?_⟩
  · have hm := h.mass.const_mul r.val
    rw [mul_zero] at hm
    refine hm.congr fun i => ?_
    simp only [Reheat.zoomMesh, Dilation.mesh, mul_inv, inv_inv, mul_assoc]
  · have ht := Endpoint.axial_limit hS h hs r.property (Reheat.distance_limit h.fine r.property)
    have hu := ht.div_const (r.val ^ (-2*Δ))
    rw [div_self hg.ne'] at hu
    refine hu.congr' ?_
    filter_upwards [Tendsto.eventually_le_const zero_lt_one hv] with i hi
    rw [Reheat.zoomUnit_sq, div_mul_eq_mul_div, Reheat.distance_radius _ r.property hi]
  · have he (i : ℕ) := (Reheat.zoom_law (G := fun x => x^(-2*Δ)) (XY.freeState (b i))
      hS (fun _ => z i) (a i) r.property hg).symm
    simp_rw [he]
    rw [← zoom_fixed hs r.property]
    exact fieldLimit_map_smul (Reheat.precomp_limit h.field (spatial r.val)) tendsto_const_nhds

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
