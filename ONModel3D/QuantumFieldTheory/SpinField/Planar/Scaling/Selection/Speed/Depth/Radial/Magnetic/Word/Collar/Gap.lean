module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Place

/-! The cubic minimum width leaves a quadratic collar for every one of the finitely many omitted strips. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

open Critical Reference Finset Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Magnetic.Word.Cross (gap Place)
open scoped Classical Topology

variable {j B m H t N k : ℕ} {u : Site} {C c : ℝ}


theorem gaps (k : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ H, j^3 ≤ H →
      17 ≤ gap k H ∧ j^2 ≤ gap k H ∧ 2 * small j ≤ gap k H := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (17*(4*(k+1)))]
    with j hj hh H hH
  have hs : small j ≤ (1+j)^2 := by unfold small; rw [Nat.ceil_le]; push_cast; exact le_rfl
  have he : 17*j^2 ≤ gap k H := by
    rw [gap,Nat.le_div_iff_mul_le (by positivity),mul_right_comm]
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [← pow_succ']
    exact hH
  have hu := one_le_pow₀ (n := 2) hj
  refine ⟨(Nat.le_mul_of_pos_right _ hu).trans he,(Nat.le_mul_of_pos_left _ (by decide)).trans he,?_⟩
  exact (Nat.mul_le_mul_left _ hs).trans ((by nlinarith : 2*(1+j)^2 ≤ 17*j^2).trans he)

theorem enough {r : ℕ} (hh : 2 * small j ≤ gap k H) :
    2 * small j ≤ gap k H * width r :=
  hh.trans (Nat.le_mul_of_pos_right _ (width_pos r))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
