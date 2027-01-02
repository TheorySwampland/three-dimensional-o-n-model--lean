module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Narrow

/-! Use one long calibrated horizon and a common shorter horizon for every real and marked reading. -/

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

open Asymptotics
open Meet (PositiveScale window)
open Meet.Weight (actual)
open Integrability (cap shorten)
open Ancestor.Horizon (Wide)
open Radial.Magnetic.Word.Trace (Narrow)

structure Nested (J J' : ℕ → ℝ) : Prop where
  wide : C.Window J
  short : Common g w J'
  subset : J' ≤ J
  order : ∀ᶠ i in g, actual w J' i ≤ actual w J i
  narrow : Narrow g (actual w J') (actual w J)

theorem nested {J₀ : ℕ → ℝ} (h : Common g w J₀) :
    ∃ J ≤ J₀, ∃ J', C.Nested J J' := by
  obtain ⟨I,hi,hw⟩ := C.select h
  obtain ⟨I',hi',hs,ho,hn⟩ := hw.common.narrow C.axis.speed
  exact ⟨I,hi,I',hw,hs,hi',ho,hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
