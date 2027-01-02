module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Envelope

/-! Uniform spatial shifts and the drift use the same calibrated expansion, including the actual choice of the response series. -/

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
    {C : Calibration hν ε δ M st l w Z hκ r f}
    [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Magnetic.Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Magnetic.Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "D₀" => st.coordinates.detector
local notation "X₀" => Modes V
local notation "d₀" => Selection.Layer.displacement D₀ (layers Z)
local notation "U₀" => C.words J a.R

theorem motion [l.NeBot] (hb : Calibration.Bound hν ε δ M) : Moving l w U₀ := by
  have h := a.window.common
  have hr := Contact.room C.axis.speed h.nonneg h.room
  obtain ⟨h₁,h₂,_⟩ := Meet.Weight.separation C.axis.speed h.nonneg h.room
  exact moving C.axis.speed hr
    (Actual.Lattice.compatible (Actual.Test.tests A) (C.base J) a.R)
    (a.close hb le_rfl C.axis.speed (h₁.trans h₂).isBigO)

theorem moved_drift (h : Cylinders l w d₀ U₀) :
    let t := Meet.Posterior.Base.drift (C.base J)
      (Meet.Detection.Cylinders.operator (Actual.Test.tests A).cylinders D₀) a.R
    Selection.Path.Move.Translates l w d₀ t (fun s => t (s+1)) :=
  drift h D₀ C.axis.speed C.axis.reserve a.bound (fun i z =>
    (Actual.Test.tests A).cylinders.word_bound a.approach.bound a.response.growth i _ z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
