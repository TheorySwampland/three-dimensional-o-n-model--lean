module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Parity.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading

/-! Use the covariance of the measured input on the same retained interval as the chosen jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration

open Filter Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Joining.Passage (Sampling ComparisonData)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    (C : Calibration hν ε δ M st g w Z hκ r f)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096


open Meet (scale)
open Meet.Reading (positive cubes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Layer (Comparison displacement restartDisplacement)
open Chain.Scale.Report (Track)
open scoped Topology Chain.Scale.Nearby
open Asymptotics

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : (Modes V) → H} {sensor : (Modes V) → Reader A} {src : (Modes V) → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}

variable {C} {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (v : C.Reading J n Φ hT)


theorem Reading.internal [g.NeBot] {T : ℕ → ℕ} (ht : Tendsto T g atTop)
    (hw : ∀ᶠ s in g, T s ≤ actual w J s) :
    Word.Expense.Internal g T V.U.letter (C.words J v.R) := by
  have hu := v.window.wide le_rfl (Word.Probe.positive ht) (Word.Probe.short ht hw)
  exact Parity.window v.h C.aligned hu hw v.response v.exact C.series
    (Physical.respects V) C.symmetric (Jet.middle C.geometry)

theorem Reading.parity [g.NeBot] {T : ℕ → ℕ} (ht : Tendsto T g atTop)
    (hw : ∀ᶠ s in g, T s ≤ actual w J s) :
    Word.Expense.Parity g T V.U.letter (C.words J v.R) :=
  (v.internal ht hw).parity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
