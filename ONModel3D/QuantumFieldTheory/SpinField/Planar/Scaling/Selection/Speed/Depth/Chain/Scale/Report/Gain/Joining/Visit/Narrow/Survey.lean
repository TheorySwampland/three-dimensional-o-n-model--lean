module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Result

/-! Use a single physical calibration for arbitrary probe lengths and
subvisits. The whole-panel bound and translated moments concern exactly
the same word coefficients, on the original inversion interval. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading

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
    {C : Calibration hν ε δ M st g w Z hκ r f}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (h : C.Reading J n Φ hT) [g.NeBot]

theorem subresponse (hl : l ≤ g) :
    Compare.Response l (actual w J) (C.base J) (Test.tests A).mass
      ((Test.tests A).cylinders.operator st.coordinates.detector) h.R := by
  have he : Letter.Experiment V.K st.setup.orthonormalBasis.toBasis st.coordinates.detector
      (MvPowerSeries.subst st.coordinates.inverse ∘
        Letter.Center.Test.words V.estimates st.setup.dynamics.Q) (Φ.letter 0) := by
    rw [h.letter]
    exact st.coordinates.experiment
  exact h.exact.response C.aligned he h.returns h.approach h.response l hl

theorem whole (hl : l ≤ g) (hp : PositiveScale l a)
    (ho : Meet.window a =O[l] fun s => (actual w J s:ℝ)) :
    Integrability.Whole l a (actual w J) (layers Z) (C.words J h.R) :=
  Integrability.whole (h.h.filter_mono hl) C.reliable C.aligned C.axis.speed h.window.common
    hl (h.subresponse hl) (h.exact.filter_mono hl) h.window.spatial hp ho

theorem moments (hl : l ≤ g) (hp : PositiveScale l a)
    (ho : Meet.window a =O[l] fun s => (actual w J s:ℝ)) :
    Offset.Moments l a (actual w J) (layers Z) (C.words J h.R) :=
  Offset.moments (h.h.filter_mono hl) C.aligned C.axis.speed h.window.common hl
    (h.subresponse hl) (h.exact.filter_mono hl) h.window.spatial hp ho
    (h.window.space.located C.axis.speed h.window.common hl hp ho)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
