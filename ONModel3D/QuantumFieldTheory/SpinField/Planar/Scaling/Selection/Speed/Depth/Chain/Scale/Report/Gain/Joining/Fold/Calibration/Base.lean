module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Ray

/-! Both stationary and adjacent comparisons use these same sample, detector and response maps. -/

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

open Meet
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Asymptotics

abbrev samples : ∀ s i, Reading.Sample (Test.tests A) (layers Z s i) :=
  Test.samples hκ (C.axis.track le_rfl 0).floor

variable [FiniteDimensional ℝ (Modes V)]

abbrev base (J : ℕ → ℝ) : Base ℕ (Modes V) (Test.Dual A) :=
  Row.base C.samples (Row.rows w J (measured_rows (Jet.row C.R C.F)))
    (st.coordinates.detector.pull V.K)

abbrev words (J : ℕ → ℝ)
    (R : ℕ → FormalMultilinearSeries ℝ (Modes V) (Sequence (Modes V × Test.Dual A))) :
    ℤ → Reference.Expansion ℕ A (Modes V) :=
  (Test.tests A).cylinders.words (C.base J) R

variable {C}

omit [FiniteDimensional ℝ (Modes V)] in
theorem Window.linked (hw : C.Window J) (hl : l ≤ g) {n : ℕ}
    {p : ℕ → ℤ → Letters A} {v : Letters A}
    (h : Linked l w n V.K v κ st.coordinates.detector p (layers Z)) :
    Ancestor.Horizon.Wide g l w J (size st.coordinates.detector p (layers Z) w n) C.R C.S := by
  obtain ⟨h₁,h₂,_⟩ := Weight.separation C.axis.speed hw.common.nonneg hw.common.room
  exact hw.wide hl h.positive (h.length.trans ((h₁.trans h₂).mono hl).isBigO)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
