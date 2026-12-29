module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fold.Weight

/-! The real Choi reshuffling interchanges the middle two tensor indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)

variable {I : Type}

def reshuffle (A : Matrix (D I) (D I) ℝ) : Matrix (D I) (D I) ℝ :=
  Matrix.of fun r c =>
    let p := paired I I (r,c)
    A p.1 p.2

theorem reshuffle_apply (A : Matrix (D I) (D I) ℝ) (i k j l : I) :
    reshuffle A (i,k) (j,l) = A (i,j) (k,l) := rfl

theorem reshuffle_involutive : Function.Involutive (reshuffle (I := I)) := by
  intro A
  ext ⟨i,k⟩ ⟨j,l⟩
  rfl

@[simp] theorem reshuffle_reshuffle (A : Matrix (D I) (D I) ℝ) :
    reshuffle (reshuffle A) = A :=
  reshuffle_involutive A

theorem reshuffle_zero : reshuffle (0 : Matrix (D I) (D I) ℝ) = 0 := rfl

theorem reshuffle_add (A B : Matrix (D I) (D I) ℝ) :
    reshuffle (A+B) = reshuffle A + reshuffle B := rfl

theorem reshuffle_sub (A B : Matrix (D I) (D I) ℝ) :
    reshuffle (A-B) = reshuffle A - reshuffle B := rfl

theorem reshuffle_smul (r : ℝ) (A : Matrix (D I) (D I) ℝ) :
    reshuffle (r • A) = r • reshuffle A := rfl

theorem reshuffle_sum {J : Type*} (s : Finset J) (A : J → Matrix (D I) (D I) ℝ) :
    reshuffle (∑ j ∈ s, A j) = ∑ j ∈ s, reshuffle (A j) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [reshuffle_apply,Matrix.sum_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
