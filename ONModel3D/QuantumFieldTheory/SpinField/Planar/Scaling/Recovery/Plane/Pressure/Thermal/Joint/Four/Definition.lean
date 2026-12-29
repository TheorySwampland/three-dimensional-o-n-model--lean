module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Labels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer

/-! Open thermal amplitudes for the four holes and their complement in
the same physical row and column labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four

open Balance.Heat.Board.Pillow
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical

set_option synthInstance.maxSize 1024

def inner (d a b c : ℕ+) (L g n : ℕ) :=
  let l := innerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) four
  (openMat (D.layer n) L g).submatrix (l.prodCongr l) (Equiv.refl _)

def outer (d a b c : ℕ+) (L g n : ℕ) :=
  let r := outerLabels d a b c L n
  let D := surface (alternate d a) (alternate b c) fourᶜ
  let γ := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
    (fun _ => Finset.mem_compl)
  let u := (γ 1).arrowCongr (Equiv.refl (Angular.Bits n))
  let v := (γ 0).arrowCongr (Equiv.refl (Angular.Bits n))
  (openMat (D.layer n) L g).submatrix (r.prodCongr r) (colEquiv L g u v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four
end
