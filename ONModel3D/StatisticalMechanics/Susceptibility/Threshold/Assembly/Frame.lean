module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Trajectory
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Window
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Identity
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Pairing.Definition

/-! One lattice experiment for the two ends of the trajectory.
The unit and the translation use four times the peak radius. The
reference and the remote reading use the same outer history, and all
four limiting functions are taken from this one frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open Filter PhaseDiagram Synchronous Determinant QuantumFieldTheory.SpinField
open Critical Planar.Scaling
open Projection (State rebase mesh mesh_pos)
open Decay.Tensor (corner)
open NonGaussian.Threshold (axial_pos)

variable {S : LatticeFamily} {hS : IsRawField S} {f : RealTest} {ρ τ β : ℝ}

namespace Trajectory

variable {ν : State} (T : Trajectory ν hS f ρ τ)

def frame (t i : ℕ) : Determinant.Frame :=
  let R := mesh T.s T.n i
  let hN := base_pos T.pos T.n
  let Y := Far.window ν hS f (mesh_pos (n := T.J) (hN i))
  let X := fun j => Orbit.window ν hS f (T.pos j)
  { a := Pairing.unit ν R
    H := cov ν (Orbit.reading ν hS f hN i t) Y
    X := fun y => Line.moveBy (corner R y) (insertion ν T.s T.n X i)
    Y := Y
    site := corner R }

theorem scale [NonGaussian.IsBoundaryPhase β]
    (U : Trajectory (XY.freeState β) hS f ρ τ) (t : ℕ) :
    Scale β (U.frame t) (mesh U.s U.n) := by
  refine ⟨Projection.mesh_late U.grow _,Eventually.of_forall fun i => ?_,
    Eventually.of_forall fun _ => rfl⟩
  exact Real.sq_sqrt (axial_pos (NonGaussian.Threshold.free_boundary (β := β))
    (mesh U.s U.n i)).le

end Trajectory
end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
end
