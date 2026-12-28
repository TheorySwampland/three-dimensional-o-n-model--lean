module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Conformal

/-! One inversion radius per field law suffices. Rigid motions transfer
the ratio identity to every dilation without any comparison between
two distinct members of the family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Pair (axisPoint axis_ne)
open Equator.Rigid.Reflect (away)
open Reheat.Reconstruction (inverted)
open Infrared (zoom)
open UniqueCFT.Kelvin (positions)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {m : ℕ}

def Single (S : LatticeFamily) (P : FieldLaw 2) : Prop :=
  Trial S P 2 ∧ ∃ᶠ m in atTop, Trial S P m

theorem Inverts.all (h : Inverts P m) (hS : IsRawField S) (hP : P ∈ family S)
    (hr : 0 < r) : Stable P m r := by
  intro X hi _
  have he : UniqueCFT.sqLength (axisPoint (Real.sqrt r)) = r := by
    simp [UniqueCFT.sqLength,dotProduct,axisPoint,Pi.single_apply,Real.mul_self_sqrt hr.le]
  rw [← he]
  exact h.dilate hS hP (axis_ne (Real.sqrt_pos.mpr hr)) hi

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S)

include hS hg hη hc hC hP

theorem Inverts.zoom (h : Inverts P m) (hr : 0 < r) :
    Inverts (Infrared.zoom P (profile P) r) m := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive r hr
  have hs := h.all hS hP hr
  obtain ⟨_,_,_,ha⟩ := hP
  have hb := ha.dilate hS hg hη hc hr hp
  intro X hi hx
  rw [← ratio_scale ha hS hr hp hb (inverted hi),← ratio_scale ha hS hr hp hb hi,
    hs _ (inverted hi) (away hx),hs _ hi hx,h X hi hx]

theorem Trial.double (h : Trial S P m) (hr : 0 < r) : Double S P m r := by
  have ht := Real.sqrt_pos.mpr hr
  have hQ := hg.zoom_mem hη hc hC hS hP ht
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have hp' := (hg.orbit hη hc hC hS hQ).strict.positive
  have he := (h.inverts hS hP hp).zoom hS hg hη hc hC hP ht
  refine ⟨h,?_⟩
  obtain ⟨W,hw,ha⟩ := h
  refine ⟨W,hw,fun X hx => ?_⟩
  have hi := hw.1 X hx
  have hz := (ha X hx).1
  exact ⟨hz,he.test hS hQ hp' hi hz,he.test hS hQ hp' (inverted hi) (away hz)⟩

theorem Single.experiment (h : Single S P) : Experiment S P := by
  intro k _
  obtain ⟨m,hm,hk⟩ := (h.2.and_eventually (eventually_ge_atTop k)).exists
  refine ⟨1,one_pos,Eventually.frequently ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (one_pos : (0:ℝ) < 1))] with t ht
  exact ⟨ht,h.1.double hS hg hη hc hC hP ht,m,hk,hm.double hS hg hη hc hC hP ht⟩

theorem Single.conformal (h : Single S P) :
    Scales P (axisDimension P) ∧ 1/2 < axisDimension P ∧ axisDimension P < 3/4 ∧
    Conformal (componentKernel P) (axisDimension P) :=
  (h.experiment hS hg hη hc hC hP).conformal hS hg hη hc hC hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
end
