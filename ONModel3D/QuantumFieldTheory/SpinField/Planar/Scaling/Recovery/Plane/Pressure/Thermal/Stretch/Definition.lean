module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Entry

/-! The unnormalized four-hole densities and the corresponding physical
weight of a single aperture. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Thermal.Pillow (alternate four)
open Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 1024

variable (d a b c : ℕ+) (L g n : ℕ)

def inner :=
  let e := innerLabels d a b c L n
  let S := surface (alternate d a) (alternate b c) four
  (Time.active (S.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

def outer :=
  let e := outerLabels d a b c L n
  let S := surface (alternate d a) (alternate b c) fourᶜ
  (Time.active (S.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

theorem inner_gram :
    let A := Joint.Four.inner d a b c L g n
    inner d a b c L g n = A*Aᵀ := (Joint.Four.inner_gram d a b c L g n).symm

theorem outer_gram :
    let B := Joint.Four.outer d a b c L g n
    outer d a b c L g n = B*Bᵀ := (Joint.Four.outer_gram d a b c L g n).symm

def Single.value (h : Matrix (Active d L n) (Active d L n) ℝ) : ℝ :=
  (Single.matrix d a b c L g n * twice (twice h)).trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
