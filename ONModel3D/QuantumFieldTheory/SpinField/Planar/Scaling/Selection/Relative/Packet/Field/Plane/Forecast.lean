module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mirror.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Pair
import Mathlib.Tactic.Linarith

/-! The reflected half of a measurable letter observable is
paired through the actual magnetic midplane. This identity
uses the entire common record before any tangential limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Equator.Rigid (normalizedLaw)
open MeasureTheory NonGaussian
open Recovery.Strong.Magnetic (info)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem mirror_upper :
    @Measurable (Field 2) (Field 2) (info belowPlane) (info above) mirrorField := by
  apply mirror_info
  intro x hx
  change Collision.Mirror.point (1/2) x 0 < 1/2
  rw [Collision.Mirror.point_apply,ite_eq_left rfl]
  linarith only [show 1/2 < x 0 from hx]

theorem mirror_lower :
    @Measurable (Field 2) (Field 2) (info above) (info belowPlane) mirrorField := by
  apply mirror_info
  intro x hx
  change 1/2 < Collision.Mirror.point (1/2) x 0
  rw [Collision.Mirror.point_apply,ite_eq_left rfl]
  linarith only [show x 0 < 1/2 from hx]

theorem forecast_norm (x : Radial.Ambient Q) : ‖forecast Q x‖ ≤ ‖x‖ :=
  Projection.bound middle_le x

theorem forecast_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {x : regular v.fixed} {Y : Radial.Ambient Q}
    (hx : AEStronglyMeasurable[info above] (lift v x.val) (normalizedLaw Q).toMeasure)
    (hy : AEStronglyMeasurable[info above] Y (normalizedLaw Q).toMeasure) :
    ⟪forecast Q (lift v (x+theta v x).val),Y⟫ = 2 * ⟪lift v (theta v x).val,Y⟫ := by
  have he : lift v (theta v x).val = Projection.pull (mirror_preserving v) (lift v x.val) :=
    Lp.ext ((lift_theta v x).trans (Lp.coeFn_compMeasurePreserving _ (mirror_preserving v)).symm)
  rw [Submodule.coe_add,map_add,he]
  exact Projection.twice (middle_markov v.system hν hS hp hQ) (mirror_preserving v)
    mirror_twice mirror_upper mirror_lower (fun _ => mirror_positive v hν hS hp hQ) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
