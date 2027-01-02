module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Visiting

/-! Read the exact overlap at the level of a calibrated family. Its original detector determines the one common reference law at each shifted visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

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


set_option maxHeartbeats 3000000
set_option maxRecDepth 6128

theorem calibrated [l.NeBot] (hJ : Depth.Common l w J')
    (hn : ∀ᶠ s in l, actual w J' s ≤ actual w J s) (k : ℕ) :
    ∀ᶠ s in l, Line w J' (C.words J a.R) a.R s k := by
  let u := Actual.measured_rows (Actual.Jet.row C.R C.F)
  have h := Density.Graph.Measure.visiting (hz := (C.axis.track le_rfl 0).floor) (u := u)
    (R := a.R) (J := J) (w := w) (hκ := hκ) (D := st.coordinates.detector)
    (D' := st.coordinates.detector.pull V.K) C.hz a.exact a.response
  have hp := Rebase.signed_overlap (Z₀ := C.samples) (G := Actual.Jet.row C.R C.F)
    (R := a.R) (J := J) (w := w) (b := st.setup.orthonormalBasis.toBasis)
    (D := st.coordinates.detector) (K := V.K) C.aligned C.axis.speed a.window.common
    a.exact a.response st.coordinates.experiment k
  let q := fun t => Actual.Test.sample (Z t) (Meet.Reading.positive (C.hz t) hκ)
  exact line (a := fun s => (q s).law) (u := u)
    (U := C.words J a.R) (R := a.R) (k := k) C.axis.speed hJ hn a.response.zero
    (fun s => (q s).law_one) h hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
