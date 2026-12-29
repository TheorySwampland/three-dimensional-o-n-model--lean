module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Word

/-! Relabel each time coordinate of the boundary words. A common
relabeling of both amplitudes preserves their overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Matrix

variable {I I' K K' : Type}

def rowEquiv (L : ℕ) (u : I ≃ I') :
    ((Fin L → I) × (Fin L → I)) ≃ ((Fin L → I') × (Fin L → I')) :=
  let e := Equiv.arrowCongr (Equiv.refl (Fin L)) u
  e.prodCongr e

def colEquiv (L g : ℕ) (u : I ≃ I') (v : K ≃ K') :
    ((Fin g → I × K) × (Fin L → K) × (Fin g → I × K) × (Fin L → K)) ≃
      ((Fin g → I' × K') × (Fin L → K') × (Fin g → I' × K') × (Fin L → K')) :=
  let e := Equiv.arrowCongr (Equiv.refl (Fin g)) (u.prodCongr v)
  let f := Equiv.arrowCongr (Equiv.refl (Fin L)) v
  e.prodCongr (f.prodCongr (e.prodCongr f))

theorem openMat_relabel {J : Type} [Fintype J] [DecidableEq J]
    (u : I ≃ I') (v : K ≃ K') (A : I' × K' → Matrix J J ℝ) (L g : ℕ) :
    openMat (A ∘ (u.prodCongr v)) L g =
      (openMat A L g).submatrix (rowEquiv L u) (colEquiv L g u v) :=
  rfl

theorem trace_cross_relabel {X X' Y Y' : Type}
    [Fintype X] [Fintype X'] [Fintype Y] [Fintype Y']
    (e : X ≃ X') (f : Y ≃ Y') (A B : Matrix X' Y' ℝ) :
    (A.submatrix e f * (B.submatrix e f)ᵀ).trace = (A * Bᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  calc
    _ = ∑ x : X, ∑ y : Y', A (e x) y * B (e x) y :=
      Finset.sum_congr rfl fun x _ => f.sum_comp _
    _ = _ := e.sum_comp (fun x => ∑ y, A x y * B x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
