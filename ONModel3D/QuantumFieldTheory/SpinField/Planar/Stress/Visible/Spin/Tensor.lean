module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Family
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! Recover the symmetric traceless tensor and its infinitesimal
rotation law from one cubic component. No multiplicity assumption
is used in this reconstruction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {A : Angular E} {u : E} {d : ℝ}

namespace ShearOrbit

variable (h : ShearOrbit A u)
include h

theorem xz : A.X (A.Z u) = A.Y u := by
  have he := A.ZX u
  rw [h.zx, two_smul] at he
  exact (add_left_cancel (sub_eq_iff_eq_add.mp he)).symm

theorem xy : A.X (A.Y u) = -A.Z u := by
  rw [sub_eq_iff_eq_add.mp (A.XY u), h.yx]
  module

theorem xzy : A.X (A.Z (A.Y u)) = (2:ℝ) • u := by
  have he := A.ZX (A.Y u)
  rw [h.xy, map_neg, h.zz, h.yy] at he
  rw [show A.X (A.Z (A.Y u)) = - -u - -u by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (sub_eq_iff_eq_add.mp he).symm]
  module

theorem yzy : A.Y (A.Z (A.Y u)) = -(2:ℝ) • A.Z u := by
  rw [sub_eq_iff_eq_add.mp (A.YZ (A.Y u)), h.yy, map_neg, h.xy]
  module

theorem zzy : A.Z (A.Z (A.Y u)) = -(4:ℝ) • A.Y u := by
  have h₁ := sub_eq_iff_eq_add.mp (A.YZ u)
  have h₂ := sub_eq_iff_eq_add.mp (A.YZ (A.Z u))
  rw [h.zz, map_neg, h.xz, h₁, map_add, h.zx] at h₂
  rw [show A.Z (A.Z (A.Y u)) = -A.Y u - (A.Y u + (2:ℝ) • A.Y u) by
    rw [eq_sub_iff_add_eq, add_comm, add_assoc]
    exact h₂.symm]
  module

end ShearOrbit

def tensor (A : Angular E) (u : E) : Family E :=
  ![![(1 / 3 : ℝ) • (-(2 : ℝ) • A.X u - A.Z (A.Y u)), u, A.Z u],
    ![u, (1 / 3 : ℝ) • (A.X u - A.Z (A.Y u)), A.Y u],
    ![A.Z u, A.Y u, (1 / 3 : ℝ) • (A.X u + (2 : ℝ) • A.Z (A.Y u))]]

theorem tensor_difference (A : Angular E) (u : E) :
    tensor A u 0 0 - tensor A u 1 1 = -A.X u := by
  simp [tensor]
  module

theorem ShearOrbit.covariant (h : ShearOrbit A u) : Covariant A (tensor A u) where
  symmetric i j := by fin_cases i <;> fin_cases j <;> rfl
  traceless := by simp [Fin.sum_univ_three, tensor]; module
  X i j := by
    fin_cases i <;> fin_cases j <;> simp [action, tensor, h.xx, h.xy, h.xz, h.xzy] <;> module
  Y i j := by
    fin_cases i <;> fin_cases j <;> simp [action, tensor, h.yx, h.yy, h.yzy,
      sub_eq_iff_eq_add.mp (A.YZ u)] <;> module
  Z i j := by
    fin_cases i <;> fin_cases j <;> simp [action, tensor, h.zx, h.zz, h.zzy] <;> module

theorem Turns.exists_shear (R : Turns A) (hp : A.Positive d) (hd : d ≤ 3)
    (hx : R.X.move (π/2) u = -u) (hy : R.Y.move π u = -u) (hz : R.Z.move π u = -u) :
    ∃ q, Covariant A q ∧ q 0 1 = u :=
  ⟨_, (R.shear hp hd hx hy hz).covariant, rfl⟩

theorem Turns.exists_diagonal (R : Turns A) (hp : A.Positive d) (hd : d ≤ 3)
    (hx : R.X.move (π/2) u = -u) (hy : R.Y.move π u = u) (hz : R.Z.move π u = u) :
    ∃ q, Covariant A q ∧ q 0 0 - q 1 1 = u := by
  obtain ⟨w, hw, hu⟩ := R.diagonal hp hd hx hy hz
  exact ⟨_, hw.covariant, (tensor_difference A w).trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
