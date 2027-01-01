module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Shifted

/-! Exact conjugacy between the measured oriented transition and
the transition used in the unreflected estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling

open Network Network.Flow
open Registration
open Atlas (Cell)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mark (negative)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {F : Frame κ} {M : Model F} {K τ H : ℝ} {s : Spacing} {n b m : ℕ}
    (X : Supply κ Q Δ p d u η)

local notation "W" => Carrier.Common (Mass X.F u)
local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

local notation "τ₀" => (X.m.a*X.F.ratio.val^3)

open Projection.Carrier (enter leave pure)
open Projection.Orientation (offset)
open Slot (dimension)

variable (S : low Q Δ p →L[ℝ] Mass X.F u)
    (h : Patch.Link M K (X.m.a*X.F.ratio.val^3) s n b m)
    (q : ∀ x : Cell (n*b), Patch.Station M Cell.center x H)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) H s n)
    (v : Table.Map X.F.Tone) {δ : ℝ} (hδ : 0 ≤ δ) (hd : δ ≤ 2)
    (x : Cell (n*b))

local notation "a₀" => h.outlet q hδ hd
local notation "parent" => Cell.parent h.pos x
local notation "z₀" => offset K parent x
local notation "D" => point X h q v δ S (lookup X a₀) (lookup X a) x
local notation "R" => Patch.edge X h a₀ a (Orientation.choose x) z₀ v δ

theorem edge (y : W) :
    D y = recover X S a parent (R (slide X S a₀ x y)) := by
  rw [point_apply,recover,slide,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Patch.edge,Stream.transfer,plate,plate,Carrier.move_enter]
  rw [Reflected.choose_parent,Carrier.leave_enter,Orientation.offset,Reflected.choose_parent]
  rfl

theorem edge_pure (y : E) :
    D (pure y) = orient parent (R (pure y)) := by
  rw [edge,slide_pure,Patch.edge_pure,recover_zero]

theorem blind : Carrier.Blind D := by
  intro g
  let i := Orientation.choose x
  let A := Stream.localMap X (Band.shift K (Cell.parent h.pos i) i) v m
  let z := (0:E) + -(S (lookup X a₀ {x} 0))
  let y := Reflected.side x 0
  change A (z,h.scan i (q i) δ y) + S (lookup X a {parent}
      (Reflected.side parent (h.climb i y))) = 0
  have hz : z = 0 := by simp only [z,map_zero,neg_zero,add_zero]
  have hy : y = 0 := map_zero _
  rw [hz,hy,map_zero,map_zero,map_zero,map_zero,map_zero,add_zero]
  exact map_zero A

end Coupling

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
