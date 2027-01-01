module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Exact.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Series

/-! Read both the directional column and the original field jets from the same calibrated windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact

open Filter Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary)
open Selection.Letter.Packet.Field (Model)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}

variable {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {st : Stationary V} (C : Actual.Bridge.Calibration hν ε δ M st g w Z hκ r f)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

def profile : Profile V g w Z st.coordinates.detector hκ r f C.S (Jet.row C.R C.F) :=
  ⟨ν,hν,ε,δ,C.L,C.W,C.R,C.a,C.hz,C.hh,Actual.Bridge.lower C.geometry (le_max_right ..),
    C.traced,C.omitted,C.positive,C.axis,C.data,C.u,C.b,C.ρ,C.Y,C.F,C.series,rfl⟩

theorem certified (hsmall : ε ≤ cutoff hν) (hm : level hν ≤ M) :
    (profile C).Certified :=
  ⟨hsmall,Actual.Bridge.lower C.geometry (hm.trans (le_max_left ..))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Exact
end
