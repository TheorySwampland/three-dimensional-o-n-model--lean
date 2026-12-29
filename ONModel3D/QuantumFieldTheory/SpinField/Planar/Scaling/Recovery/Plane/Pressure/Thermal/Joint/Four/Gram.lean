module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Modes

/-! The Gram matrices of the two amplitudes are the relabeled active
thermal densities. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Pressure.Thermal.Pillow (alternate four)
open _root_.Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

private theorem gram_submatrix {X X' Y Y' : Type} [Fintype Y] [Fintype Y']
    (A : Matrix X' Y' ℝ) (u : X ≃ X') (v : Y ≃ Y') :
    A.submatrix u v * (A.submatrix u v)ᵀ = (A*Aᵀ).submatrix u u := by
  rw [transpose_submatrix, submatrix_mul_equiv]

theorem inner_gram (d a b c : ℕ+) (L g n : ℕ) :
    let l := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    inner d a b c L g n * (inner d a b c L g n)ᵀ =
      (Time.active (D.layer n) L g).submatrix (l.prodCongr l) (l.prodCongr l) := by
  dsimp only [inner]
  rw [gram_submatrix]
  rfl

theorem outer_gram (d a b c : ℕ+) (L g n : ℕ) :
    let r := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    outer d a b c L g n * (outer d a b c L g n)ᵀ =
      (Time.active (D.layer n) L g).submatrix (r.prodCongr r) (r.prodCongr r) := by
  dsimp only [outer]
  rw [gram_submatrix]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Four
end
