module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Families

/-! Recover the two physical settings and a common route at order one directly from the chosen calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    (C : Calibration hν ε δ M st l w Z hκ r f)

open Meet.Trajectory (Position)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (spreadLayers valid_along)
open Actual.Residual (view unitScale)
open Actual.Stream (difference)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Actual.Update (Layers)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "P" => (fun s => layers Z (s+1))
local notation "Q₀" => layers Z
local notation "α" => Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1
local notation "y₀" => unitScale (Actual.size D₀ (fun s => layers Z (s+1)) (layers Z) w 1)

variable (μ : Schedule) (i : Position l (Actual.size st.coordinates.detector
  (fun s => layers Z (s+1)) (layers Z) w 1))

local notation "j₀" => now i.val
local notation "j₁" => thenAt i.val
local notation "S₀" => smaller C.S (now i.val) (thenAt i.val)
local notation "P₁" => view i.val (fun s => layers Z (s+1))
local notation "Q₁" => view i.val (layers Z)
local notation "Sₙ" => (fun s => le_min (C.geometry.floor (now i.val s))
  (C.geometry.floor (thenAt i.val s)))

include C

theorem linked : Actual.Linked l w 1 V.K V.q κ D₀ P Q₀ :=
  (C.axis.restart (C.data (schedule 0)) le_rfl (by decide : 0 < 1)).1

theorem present :
    occurrence l l y₀ C.R j₀ Q₁ (fun s => chain Z (C.a s)) :=
  locate (linked C) i C.geometry le_rfl C.axis.speed

theorem upcoming :
    occurrence l l y₀ C.R j₁ P₁ (fun s => chain Z (C.a s)) :=
  locate_next (linked C) i C.geometry le_rfl C.axis.speed

theorem both_wide : Actual.Overlap.Wide l y₀ S₀ :=
  panel_wide C.geometry (present C i) (upcoming C i)

theorem both_settings :
    Actual.Overlap.Setting ν δ V.interior V.U.letter l y₀ Q₁ S₀ ∧
    Actual.Overlap.Setting ν δ V.interior V.U.letter l y₀ P₁ S₀ :=
  ⟨setting C.geometry C.hh (C.data (schedule 0)) (present C i) (both_wide C i),
    setting C.geometry C.hh (C.data (schedule 0)) (upcoming C i) (both_wide C i)⟩

theorem both_route : Actual.Inset.RouteTo ν V.interior κ ε C.L l Z l y₀ Q₁ S₀ :=
  route (linked C) i (Actual.Bridge.lower C.geometry
    (le_trans (le_max_left ..) (le_max_right ..))) le_rfl C.axis.speed C.hz C.hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
