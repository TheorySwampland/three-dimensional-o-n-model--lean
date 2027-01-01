module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Series

/-! Use the genuine physical run on the whole retained interval. Its spin symmetry is inherited by every stage. -/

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


open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric)

theorem symmetric [g.NeBot] :
    ∀ᶠ s in g, ∀ i ≤ 2*C.R s, Symmetric V.U.letter (chain Z (C.a s) i) := by
  let _ := C.W.finite
  have hh (s i : ℕ) : Homogeneous (chain Z (C.a s) i) := C.hh (C.a s + (i+1))
  have hq (s i : ℕ) : Lower (chain Z (C.a s) i) κ := C.hz (C.a s + (i+1))
  have hc := lower (lower C.geometry (le_max_right ..)) (le_max_left _ _)
  obtain ⟨z,_⟩ := C.W.start V.interior hκ hq hc.floor hh C.omitted C.positive
    (C.axis.lower _ C.axis.fixed) hc.hr hc.spans hc.large hc.windows
  filter_upwards [z.genuine] with s hs i _
  exact hs.symmetric hν i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
