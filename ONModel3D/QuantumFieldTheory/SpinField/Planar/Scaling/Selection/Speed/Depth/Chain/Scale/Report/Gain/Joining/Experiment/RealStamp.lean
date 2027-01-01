module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Unweight.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Reference

/-! The printed real base sheet uses the same spherical law, dual and protected endpoints as the low price menu. Retain the resulting stamp and both invariances. -/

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
open Calibration.High.Interpret (Stamp)
open Selection.Letter.Period.Magnetic.Initial.Place (Invariant)
open Selection.Network.Flow.Grade (law law_similar law_dilates law_agrees)
local notation "L₀" => Selection.Network.Flow.Grade.law (normalizedKernel Q) Δ
local notation "K" => normalizedKernel Q
local notation "V" => Flow.value X.F.cost X.F.period_pos X.o η.width

theorem real_printed :
    t.book.Printed L₀ X.m.D.toLinearMap X.F
      (Flow.reference K Δ X.k X.F.protect X.F.ratio.val) :=
  Mark.Book.printed_reference X.valid.fit he X.valid.prints X.valid.linear.dual
    (law_agrees K Δ) (law_similar (Spherical.Cell.base sp).conformal)

theorem real_invariant (hd : 3 ≤ d) : Invariant X.F V := by
  apply X.invariant (b := t.book) (D := X.m.D.toLinearMap) hd
    (law_similar (Spherical.Cell.base sp).conformal)
  rw [X.ordinary_sheet hd η]
  exact real_printed sp e X t he

def realStamp : Stamp X.h X.m.a X.o (X.F.slice X.o η.width) := by
  refine ⟨t.book,L₀,X.m.D.toLinearMap,Flow.reference K Δ X.k X.F.protect X.F.ratio.val,
    X.F.ratio.val^(-Δ),X.m.positive,he,(law_agrees K Δ).real_dual X.valid X.m.control.dual',
    law_dilates (Spherical.Cell.base sp).conformal X.F.ratio,real_printed sp e X t he,?_⟩
  rw [X.F.put_slice]
  exact X.stable η

theorem real_preserves : Cube.Preserves X.F V := by
  have h := Cube.preserves (realStamp sp e X t he) (Cube.coherent t) t.invariant rfl
    (Spherical.Cell.base sp) sp.orthogonal
  rw [X.F.put_slice] at h
  exact h

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
