module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Baseline

/-! All comparison directions supplied by the reading have room on
the same smaller window. Their signed source coefficients have the
same base expectation on every layer of the original response. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual

open Filter Asymptotics Reference Meet
open Chain.Scale.Report (gap layers)

section

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b n : ℕ} {K : Channel b A} {u : Letters A}
    {l : Filter ℕ} {w J : ℕ → ℝ} {D : Detector A X} {κ : ℝ}
    {p z : ℕ → ℤ → Letters A}

theorem Linked.graph_room (h : Linked l w n K u κ D p z) (hJ : Common l w J) :
    Weight.Room l (size D p z w n) (Meet.Weight.threshold w J) (Meet.Weight.actual w J) ∧
    ∀ᶠ i in l, ‖gap D p z i 0‖ ≤ size D p z w n i := by
  obtain ⟨ht,ha,_⟩ := Weight.separation h.speed hJ.nonneg hJ.room
  exact ⟨Weight.Room.of_little h.positive (h.length.trans_isLittleO ht) ha
    (.of_forall fun _ => Real.sqrt_nonneg _),
    h.speed.pos.mono fun _ hs => le_add_of_nonneg_right (pow_nonneg hs.le _)⟩

end

namespace Bridge.Calibration.Reading

open MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open scoped Classical Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Word A m)} {f : ℕ → Layers A}
    {C : Calibration hν ε δ M st g w Z hκ r f}

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes V → H} {sensor : Modes V → Reader A} {src : Modes V → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src
      (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (h : C.Reading J n Φ hT)

set_option maxHeartbeats 900000 in
theorem profile_base (i : ℕ) (k : ℤ) (S : Finset Site) :
    Magnetic.Word.Profile.base ∘ Magnetic.Word.Profile.test (S := S) (C.words J h.R) i k =
      Meet.Mixing.mean (layers Z i k) S :=
  Magnetic.Word.Survey.baseline_test h.approach h.response i k S

end Bridge.Calibration.Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual
