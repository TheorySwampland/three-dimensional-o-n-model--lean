module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile

/-! # Euclidean rotations in the coordinates of the net -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open QFTInfra.Foundation

/-- A common orthogonal motion of the centers and their windows. -/
def turn (g : SpinGroup 3) (x : Point 2) : Point 2 :=
  (g.val (WithLp.toLp 2 x)).ofLp

theorem continuous_turn : Continuous fun p : SpinGroup 3 × Point 2 => turn p.1 p.2 := by
  have hA : Continuous fun p : SpinGroup 3 × Point 2 => p.1.val :=
    continuous_subtypeVal.comp continuous_fst
  exact PiLp.continuous_ofLp 2 _ |>.comp
    (hA.clm_apply ((PiLp.continuous_toLp 2 _).comp continuous_snd))

theorem turn_radius (g : SpinGroup 3) (x : Point 2) : radius (turn g x) = radius x := by
  have h (z : Point 2) : radius z = ‖WithLp.toLp 2 z‖ := by
    simp [radius, EuclideanSpace.norm_eq]
  rw [h, h]
  exact Unitary.norm_map g (WithLp.toLp 2 x)

theorem turn_le (g : SpinGroup 3) (x : Point 2) : ‖turn g x‖ ≤ 2 * ‖x‖ :=
  (Scaling.Collision.norm_le_radius _).trans ((turn_radius g x).le.trans
    (Scaling.Collision.Ring.radius_le_two_norm _))

theorem le_turn (g : SpinGroup 3) (x : Point 2) : ‖x‖ ≤ 2 * ‖turn g x‖ :=
  (Scaling.Collision.norm_le_radius _).trans ((turn_radius g x).ge.trans
    (Scaling.Collision.Ring.radius_le_two_norm _))

theorem turn_inv (g : SpinGroup 3) (x : Point 2) : turn g⁻¹ (turn g x) = x := by
  change ((Unitary.linearIsometryEquiv g⁻¹) ((Unitary.linearIsometryEquiv g)
    (WithLp.toLp 2 x))).ofLp = x
  rw [map_inv]
  exact congrArg WithLp.ofLp ((Unitary.linearIsometryEquiv g).symm_apply_apply _)

@[simp] theorem turn_zero (g : SpinGroup 3) : turn g 0 = 0 :=
  congrArg WithLp.ofLp (map_zero g.val)

theorem turn_sub (g : SpinGroup 3) (x y : Point 2) :
    turn g (x - y) = turn g x - turn g y :=
  congrArg WithLp.ofLp (map_sub g.val (WithLp.toLp 2 x) (WithLp.toLp 2 y))

theorem turn_smul (g : SpinGroup 3) (a : ℝ) (x : Point 2) :
    turn g (a • x) = a • turn g x :=
  congrArg WithLp.ofLp (map_smul g.val a (WithLp.toLp 2 x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
