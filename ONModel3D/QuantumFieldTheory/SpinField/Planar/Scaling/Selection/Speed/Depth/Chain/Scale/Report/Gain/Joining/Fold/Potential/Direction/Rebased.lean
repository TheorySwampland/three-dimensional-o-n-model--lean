module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Panel.All
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Gate.Matched

/-! Use the actual measured response and the original marked column at either side of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route Respects)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Selection.Letter.Packet.Field (Model)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Bridge (Calibration)
open scoped Classical Chain.Scale.Nearby Topology

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Actual.Update.Layers A}
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Reference.Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Reference.Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "d₀" => Selection.Layer.displacement D₀ (layers Z)
local notation "U₀" => C.words J a.R

local notation "p₀" => Exact.profile C
open Finset PowerSeries WordJet
open Actual.Ancestor.Insert (pair)
open Actual.Ancestor.Advance (panel_read)
open Posterior (crop)
open Meet.Reading (project)
open Actual.Ancestor.Shift.Scale (radius)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (Sparse next_time)
open Actual.Overlap.Interpolation (whole)
variable {I : Type} [Fintype I] {B : OrthonormalBasis I ℝ (Modes V)}
    (d : Directions (Exact.profile C) B)
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

variable [l.NeBot] {A₀ : ℕ → ℝ} {T : ℕ → ℕ}
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney (select_ball)
open Rebase

theorem Directions.rebased (hp : (Exact.profile C).Certified)
    (hn : (fun s => w (s+1)) =O[l] w) (ht : Meet.Weight.Room l w A₀ T)
    (hs : Magnetic.Word.Trace.Source l T V.K (layers Z) U₀)
    (hw : Sparse l w d₀ V.K U₀) :
    Lag.Panel.Rebased l w id d d₀ :=
  Panel.all_scopes a d hp hn ht hs hw (Gate.matched C)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
