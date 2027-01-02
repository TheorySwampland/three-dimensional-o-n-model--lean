module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Shared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Visiting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Pin

/-! The calibrated family supplies one common panel map at every signed visit in the shortened window. No relabeling or choice of sample directions depends on the diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure


open Filter Asymptotics MeasureTheory NonGaussian Critical Reference
open Meet.Weight (actual)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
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

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 6144 in
theorem family [l.NeBot] (hJ : Depth.Common l w J')
    (hn : ∀ᶠ s in l, actual w J' s ≤ actual w J s) (k : ℕ) :
    ∀ᶠ s in l, Shared w J' (C.words J a.R) a.R s k := by
  let u := Actual.measured_rows (Actual.Jet.row C.R C.F)
  have h := visiting (hz := (C.axis.track le_rfl 0).floor) (u := u)
    (R := a.R) (J := J) (w := w) (hκ := hκ) (D := st.coordinates.detector)
    (D' := st.coordinates.detector.pull V.K) C.hz a.exact a.response
  have hp := Reconcile.Rebase.signed_overlap (Z₀ := C.samples) (G := Actual.Jet.row C.R C.F)
    (R := a.R) (J := J) (w := w) (b := st.setup.orthonormalBasis.toBasis)
    (D := st.coordinates.detector) (K := V.K) C.aligned C.axis.speed a.window.common
    a.exact a.response st.coordinates.experiment k
  let q := fun t => Actual.Test.sample (Z t) (Meet.Reading.positive (C.hz t) hκ)
  exact shared (a := fun s => (q s).law) (u := u)
    (U := C.words J a.R) (Z := a.R) (k := k) C.axis.speed hJ hn a.response.zero h hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
