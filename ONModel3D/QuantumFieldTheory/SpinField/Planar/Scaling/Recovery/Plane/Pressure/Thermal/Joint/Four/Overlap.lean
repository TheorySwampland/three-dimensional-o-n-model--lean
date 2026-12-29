module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Word.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Bound

/-! The genuine four-hole states dominate the ratio of the three
partition functions. The compatible open words furnish purifications. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Thermal.Pillow (alternate four gluing)
open Scaling.Equator.Loop.Time.Light.Slab
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

def inside (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) :=
  let l := innerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) four
  (Thermal.Matrix.Z n t (D.step 0) (D.step 1))⁻¹ •
    (Time.active (D.layer n) L g).submatrix (l.prodCongr l) (l.prodCongr l)

def outside (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) :=
  let l := outerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) fourᶜ
  (Thermal.Matrix.Z n t (D.step 0) (D.step 1))⁻¹ •
    (Time.active (D.layer n) L g).submatrix (l.prodCongr l) (l.prodCongr l)

set_option maxHeartbeats 800000 in
theorem overlap (d a b c : ℕ+) (L g n : ℕ) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    let i := gluing (alternate d a) (alternate b c) four
    let o := gluing (alternate d a) (alternate b c) fourᶜ
    Flat.Z n t (2*d+2*a) (2*b+2*c) /
      Real.sqrt (Thermal.Matrix.Z n t (i.step 0) (i.step 1) *
        Thermal.Matrix.Z n t (o.step 0) (o.step 1)) ≤
      Balance.fidelity (inside d a b c L g n t) (outside d a b c L g n t) := by
  intro i o
  obtain ⟨hi,ho,hf⟩ := traces d a b c L g n t ht
  have hi' := (Thermal.Matrix.Z_pos n t (i.step 0) (i.step 1)).trans_eq hi.symm
  have ho' := (Thermal.Matrix.Z_pos n t (o.step 0) (o.step 1)).trans_eq ho.symm
  have h := normalized_overlap (inner d a b c L g n) (outer d a b c L g n) hi' ho'
  rw [normalized_gram,normalized_gram,hi,ho,hf,abs_of_pos (Flat.Z_pos ..),
    inner_gram,outer_gram] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four
end
