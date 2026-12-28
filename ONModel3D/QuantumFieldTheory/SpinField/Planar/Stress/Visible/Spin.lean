module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Tensor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The completion of either fixed cubic component is unique. The
symmetric traceless family is reconstructed inside the original
angular representation, also when that representation contains
more than one copy of the spin-two representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Angular E} {q r : Family E} {u : E} {d : ℝ}

theorem Covariant.recover (h : Covariant A q) : tensor A (q 0 1) = q := by
  have hx : A.X (q 0 1) = q 1 1 - q 0 0 := by rw [h.X]; simp [action,sub_eq_add_neg]
  have hy : A.Y (q 0 1) = q 1 2 := by rw [h.Y]; simp [action, h.symmetric 2 1]
  have hz : A.Z (q 0 1) = q 0 2 := by rw [h.Z]; simp [action]
  have hd : A.Z (q 1 2) = q 2 2 - q 1 1 := by rw [h.Z]; simp [action,sub_eq_add_neg]
  have ht : q 2 2 = -(q 0 0 + q 1 1) := by
    have he := h.traceless
    rw [Fin.sum_univ_three] at he
    exact (show q 2 2 = q 0 0 + q 1 1 + q 2 2 - (q 0 0 + q 1 1) by abel).trans
      (by rw [he, zero_sub])
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensor,hx,hy,hz,hd,ht,h.symmetric 1 0,h.symmetric 2 0,h.symmetric 2 1] <;> module

theorem Covariant.shear_of_diagonal (h : Covariant A q) :
    (1/4 : ℝ) • A.X (q 0 0 - q 1 1) = q 0 1 := by
  rw [map_sub, h.X, h.X]
  simp [action, h.symmetric 1 0]
  module

theorem Covariant.shear_ext (h : Covariant A q) (h' : Covariant A r)
    (he : q 0 1 = r 0 1) : q = r :=
  h.recover.symm.trans ((congrArg (tensor A) he).trans h'.recover)

theorem Covariant.diagonal_ext (h : Covariant A q) (h' : Covariant A r)
    (he : q 0 0 - q 1 1 = r 0 0 - r 1 1) : q = r :=
  h.shear_ext h' (by rw [← h.shear_of_diagonal, ← h'.shear_of_diagonal, he])

theorem Turns.unique_shear (R : Turns A) (hp : A.Positive d) (hd : d ≤ 3)
    (hx : R.X.move (π/2) u = -u) (hy : R.Y.move π u = -u) (hz : R.Z.move π u = -u) :
    ∃! w : Family E, Covariant A w ∧ w 0 1 = u := by
  obtain ⟨w,hw,he⟩ := R.exists_shear hp hd hx hy hz
  exact ⟨w,⟨hw,he⟩,fun _ hg => hg.1.shear_ext hw (hg.2.trans he.symm)⟩

theorem Turns.unique_diagonal (R : Turns A) (hp : A.Positive d) (hd : d ≤ 3)
    (hx : R.X.move (π/2) u = -u) (hy : R.Y.move π u = u) (hz : R.Z.move π u = u) :
    ∃! w : Family E, Covariant A w ∧ w 0 0 - w 1 1 = u := by
  obtain ⟨w,hw,he⟩ := R.exists_diagonal hp hd hx hy hz
  exact ⟨w,⟨hw,he⟩,fun _ hg => hg.1.diagonal_ext hw (hg.2.trans he.symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
