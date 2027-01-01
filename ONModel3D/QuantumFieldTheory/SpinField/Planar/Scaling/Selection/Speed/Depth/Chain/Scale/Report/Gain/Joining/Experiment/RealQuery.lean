module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.RealStamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Covector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Query
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Advance

/-! Preservation on all genuine exterior readings propagates through the marked return and the actual high query. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open Selection.Network.Eliminate (low Label averaged realize bandTurn bandTurn_apply bandTurn_mul)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixed sector action action_flow action_starProjection)
open Recovery.Letter.Restart.Symmetry (Group3)
open Coordinate (chart)
open Grade.Fixed (includeBand reduceBand)
open scoped RealInnerProductSpace Classical

namespace Price

variable {κ : Type} [Fintype κ] {Q : FieldLaw 2} {Δ P p : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ P))
local notation "L" => low Q Δ p
local notation "Z" => sector sp.system sp.orthogonal p
local notation "turn" => bandTurn sp.system sp.orthogonal

open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Acceleration.Menu (target onto)
open Acceleration (motion motion_read)
open Stress.Insertion.Radial (UnitRadius)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {u d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Calibration.High.Supply κ Q Δ p d u η)

open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen)
open Selection.Network.Eliminate (realize_turn)
open Mark.Group.Band (covariant_front)
open Mobius.Table (Outside)
open Coordinate (synth)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {a b C z : ℝ} {r β n : ℕ}
    {u₀ : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ}
    (t : Grade.Template sp e u₀ y a b C β n c₀ d₀ z)
    (he : X.F.ends = t.book.ends)
include he

open Calibration.Symmetry
open Selection.Network.Flow.Slot (Mass)
variable (hd : 3 ≤ d) {x : Mass X.F u}
    (hx : ∀ g, Cube.Same X.h X.o (Cube.push g x) x)

include hd hx

theorem exterior_fixed : ExteriorFixed sp e X x := by
  intro g n
  rw [X.row]
  refine outer_row (realStamp sp e X t he) X.c t.book he sp e
    (Mark.Group.Band.covariant_rear sp e ℝ (d := d₀) rfl) (real_preserves sp e X t he) ?_ g
  intro k
  rw [Cube.push_advance]
  exact (hx k).advance (real_invariant sp e X t he hd) n

theorem real_query : (X.m.Q x).val ∈
    Selection.Letter.Packet.Field.Annulus.Symmetry.fixed sp.system sp.orthogonal :=
  query_turn sp e X (synthesis_rotate sp e X t he) (readout_rotate sp e X t he)
    (exterior_fixed sp e X t he hd hx)

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
