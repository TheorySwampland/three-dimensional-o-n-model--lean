module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step

/-! Take both stationary estimates directly on the zero set of the selected physical chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration

open Filter Asymptotics Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open Meet (PositiveScale window)
open Meet.Weight (actual)
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g l : Filter ℕ} {w J a : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    (C : Calibration hν ε δ M st g w Z hκ r f)

set_option maxHeartbeats 650000
set_option maxRecDepth 4096

open scoped Topology
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Joining.Passage (Parameters)
open Chain.Scale.Report.Gain.Joining.History (Stage)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Chain.Scale.Report.Gain.Carrier.Balance (Book Track)
open Chain.Scale.Report.Gain.Joining.Passage.Cover (Canonical)
open Chain.Scale.Report.Gain.Joining.Passage.Prediction (uniform)

variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {o : Parameters} {J₀ : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {t : Track A r J₀ b G}
    {s : List (Stage (Word A m × U))}
    {H : Type*} [NormedAddCommGroup H] {φ : Modes V → H}
    {sensor : Modes V → Reader A} {src : Modes V → Source}
    {p : Modes V → Reference.Table A}
    {Φ : Family V.K st.coordinates.detector φ sensor src p}

include C in
theorem stationary_screen
    (hexp : ∀ᶠ i in (𝓝[{x | φ x = 0}] (0 : Modes V)), o.Realizes ν V.U.letter V.K t s (Φ.letter i))
    (hca : Canonical A r J₀ s) :
    ∃ a > (0:ℝ), ∃ E > (0:ℝ), ∃ L > (0:ℝ),
    ∀ᶠ i in (𝓝[{x | φ x = 0}] (0 : Modes V)),
      Chain.Scale.Report.Gain.Trace.Strict (Φ.letter i) ∧
      Chain.Scale.Report.Gain.Trace.Shielded r (Φ.letter i) a E ∧
      Chain.Scale.Report.Gain.Joining.Passage.Annular (Φ.letter i) (o.d/2) L :=
  uniform V.interior (C.data (schedule 0)).kernel C.positive hκ C.axis.lower hca hexp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
