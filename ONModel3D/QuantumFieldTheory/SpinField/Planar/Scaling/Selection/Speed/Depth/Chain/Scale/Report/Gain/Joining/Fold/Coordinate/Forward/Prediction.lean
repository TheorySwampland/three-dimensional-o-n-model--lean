module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Survey

/-! The actual posterior transports every moving cylinder when the two consecutive charts agree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading

open Filter Reference MeasureTheory NonGaussian Critical Asymptotics
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open Meet (PositiveScale window)
open Meet.Trajectory (Position)
open Meet.Weight (actual)
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ} {st : Stationary V}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ}
    {g l : Filter ℕ} {w J a : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    {C : Calibration hν ε δ M st g w Z hκ r f}

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (v : C.Reading J n Φ hT) [g.NeBot]

theorem prediction (hb : Bound hν ε δ M) (hl : l ≤ g) (hp : PositiveScale l a)
    (ho : Meet.window a =O[l] fun s => (actual w J s:ℝ))
    (hc : ∀ i : Position l a, Overlap.Agrees l a (fun s => move (i.val s) s)
      st.coordinates.detector C.R C.F) :
    Word.Survey.Forward l a (actual w J) V.K (C.words J v.R) := by
  have hw := v.window.wide hl hp ho
  exact Ancestor.Coordinate.Forward.result (v.h.filter_mono hl) C.aligned hw
    (v.subresponse hl) (v.exact.filter_mono hl) V.interior C.W.sites C.push C.axis_bound
    (Ancestor.Advance.Forward.moving C.series hν hb.physical (C.steps le_rfl) C.sheet
      (C.native hb 1 le_rfl) hw) hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
end
