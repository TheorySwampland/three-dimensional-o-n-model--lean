module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Short

/-! Two shell sizes suffice for a long tuple. Relative to any prescribed
protected position, either the isolated slot or every other slot lies
in the small inner ball, with the opposite side well outside it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Mesh
open Mesh.Root (Nets)


variable {I : Type} {T : Grid.Table I} {n : ℕ}
    {i : Fin n → I} {w δ : ℝ}

def Split (T : Grid.Table I) (w : ℝ) (i : Fin n → I) (l k : Fin n) (δ : ℝ) : Prop :=
  let r := fun j => ‖T.pos (i j) - T.pos (i l)‖
  (r k ≤ δ*w ∧ ∀ j, j ≠ k → 48*δ*w ≤ r j) ∨
  (48*δ*w ≤ r k ∧ ∀ j, j ≠ k → r j ≤ δ*w)

theorem split_exists (hn : n ≤ 3) (hw : 0 < w) (hf : ¬Chain.close T w n i)
    (l : Fin n) : ∃ δ : ℝ, Nets.shellScale δ ∧ ∃ k, Split T w i l k δ := by
  let r := fun j => ‖T.pos (i j) - T.pos (i l)‖
  have he : ∃ j, w/4 < r j := by
    by_contra! hs
    apply hf
    intro j k
    rw [Geometry.interaction_radius]
    refine (Collision.Ring.radius_le_two_norm _).trans ?_
    have hk : ‖T.pos (i l) - T.pos (i k)‖ ≤ w/4 := by
      rw [norm_sub_rev]
      exact hs k
    have hx := norm_sub_le_norm_sub_add_norm_sub (T.pos (i j)) (T.pos (i l)) (T.pos (i k))
    have hj : ‖T.pos (i j) - T.pos (i l)‖ ≤ w/4 := hs j
    linarith
  obtain ⟨j, hj⟩ := he
  exact Nets.separate_distances hn hw r (i := l) (by simp [r]) hj

theorem shell_positive (hδ : Nets.shellScale δ) : 0 < δ := by
  rcases hδ with rfl | rfl <;> norm_num

theorem shell_room {h M : ℝ} (hh : 0 < h) (hM : 524288 ≤ M) (hδ : Nets.shellScale δ) :
    8*h ≤ δ * (h*M) := by
  have hs := mul_le_mul_of_nonneg_left hM hh.le
  rcases hδ with rfl | rfl <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
