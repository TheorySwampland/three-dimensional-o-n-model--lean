module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Position

/-! Exact invariance of the whole compact family, before taking any
orbit endpoint. Both length and amplitude changes refer to the same
temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Length (Band input)
open Infrared (zoom spatial)

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {η c C r s : ℝ}

theorem Realization.dilate (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hs : 0 < s)
    (hp : 0 < profile P s) :
    Realization S b (zoomMesh s hs ∘ a) (fun i => zoomUnit (z i) hp) (zoom P (profile P) s) := by
  have ha := zoomMesh_vanishing h.fine hs
  refine ⟨ha, ?_, ?_, ?_⟩
  · have ht := h.mass.const_mul s
    rw [mul_zero] at ht
    refine ht.congr fun i => ?_
    simp only [Function.comp_apply, zoomMesh, Dilation.mesh, mul_inv, inv_inv, mul_assoc]
  · have ht := (h.axis hS hg hη hc hs).div_const (profile P s)
    rw [div_self hp.ne'] at ht
    refine ht.congr' ?_
    filter_upwards [Tendsto.eventually_le_const zero_lt_one ha] with i hi
    rw [observation, distance_radius _ hs hi, zoomUnit_sq, div_mul_eq_mul_div]
    rfl
  · have he (i) := (zoom_law (XY.freeState (b i)) hS (fun _ => z i)
      (a i) hs (G := profile P) hp).symm
    simp only [Function.comp_apply, he]
    exact fieldLimit_map_smul (precomp_limit h.field (spatial s)) tendsto_const_nhds

theorem Realization.profile_zoom (h : Realization S b a z P) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hs : 0 < s)
    (hp : 0 < profile P s) (hr : 0 < r) :
    profile (zoom P (profile P) s) r = profile P (r * s) / profile P s := by
  have hl := (h.dilate hS hg hη hc hs hp).axis hS hg hη hc hr
  have hu := (h.axis hS hg hη hc (mul_pos hr hs)).div_const (profile P s)
  refine tendsto_nhds_unique_of_eventuallyEq hl hu (Eventually.of_forall fun i => ?_)
  simp only [observation, Function.comp_apply, distance, zoomMesh, Dilation.mesh, mul_inv,
    inv_inv, mul_assoc, zoomUnit_sq, div_mul_eq_mul_div]

/-- Both logarithmic time directions stay in the same family. -/
theorem Growth.zoom_mem (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (hs : 0 < s) :
    zoom P (profile P) s ∈ family S := by
  obtain ⟨b, a, z, h⟩ := hP
  have hp := (h.strict hS hg hη hc hC).positive s hs
  exact ⟨_, _, _, h.dilate hS hg hη hc hs hp⟩

theorem Growth.orbit (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) : Orbit P (profile P) η := by
  obtain ⟨b, a, z, h⟩ := hP
  obtain ⟨D, hD, hb⟩ := hg.bound hη hc S
  have hp := h.strict hS hg hη hc hC
  refine ⟨hp, ⟨gridDecayConstant * (((1:ℝ)/2)⁻¹ ^ 3 + (1/2 : ℝ)⁻¹) / (1/2),
    D, fun s hs => ?_⟩, ?_⟩
  · have hv := h.dilate hS hg hη hc hs (hp.positive s hs)
    refine ⟨?_, upper_of_box hS hv.field hD (hb _ _ _ _ hv)⟩
    exact lower_of_axial (y := fun i => meshRadius (zoomMesh s hs (a i))) hS hv.fine hv.field
      (Eventually.of_forall fun i => input (b i)) (by norm_num) (by norm_num)
      (Eventually.of_forall fun _ => half_le_radius _) (hv.unit.eventually_const_le (by norm_num))
  · intro t ht ε hε
    have hx : (Pi.single 0 t : QFTInfra.Foundation.Point 2) ≠ 0 := fun he =>
      ht.ne' (by simpa using congrFun he 0)
    obtain ⟨δ, hδ, hu⟩ := moving_close hD hx hε
    refine ⟨δ, hδ, fun s hs f hf => ?_⟩
    have hv := h.dilate hS hg hη hc hs (hp.positive s hs)
    have hy := position_axis (y := fun i => distance (zoomMesh s hs (a i)) t)
      (distance_limit hv.fine ht)
    have hw := hu hS hv.fine (hb _ _ _ _ hv) hv.field hy f hf
    rw [← h.profile_zoom hS hg hη hc hs (hp.positive s hs) ht]
    exact le_of_tendsto (((hv.axis hS hg hη hc ht).div_const 2).dist tendsto_const_nhds)
      (hw.mono fun _ hw => hw.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
