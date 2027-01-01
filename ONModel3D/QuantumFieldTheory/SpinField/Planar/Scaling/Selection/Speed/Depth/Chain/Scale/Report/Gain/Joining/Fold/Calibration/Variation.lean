module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Center

/-! The two translation estimates are read from one posterior response and the same finite panels. -/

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

open Meet (scale)
open Meet.Reading (positive cubes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Layer (Comparison displacement restartDisplacement)
open Chain.Scale.Report (Track)
open scoped Topology Chain.Scale.Nearby
open Asymptotics

variable [FiniteDimensional ℝ (Modes V)] {H : Type*} [NormedAddCommGroup H]
    {φ : (Modes V) → H} {sensor : (Modes V) → Reader A} {src : (Modes V) → Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin st.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}

variable {C} {n : ℕ} {Φ : Family V.K st.coordinates.detector φ sensor src (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀}
    (v : C.Reading J n Φ hT)

open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)

theorem Reading.variation {u : Letters A} {p : ℕ → ℤ → Letters A}
    (h : Linked g w n V.K u κ st.coordinates.detector p (layers Z))
    (hf : Ray.Fits h (Jet.row C.R C.F))
    (hd : Drift.Fixed g (size st.coordinates.detector p (layers Z) w n) st.coordinates.detector p (layers Z) (Jet.row C.R C.F)) :
    Drift.Variation g (size st.coordinates.detector p (layers Z) w n) st.coordinates.detector p (layers Z) (C.words J v.R) := by
  have hw := v.window.linked le_rfl h
  have hu := v.window.space.located C.axis.speed hw.common le_rfl hw.active hw.order
  exact Drift.variation h C.aligned hf hd C.axis.speed hw.common le_rfl hw.spatial
    hu v.response v.exact

variable [g.NeBot]

theorem Reading.next_variation :
    Drift.Variation g (scale (restartDisplacement st.coordinates.detector (layers Z)) w n) st.coordinates.detector
      (fun i => layers Z (i+1)) (layers Z) (C.words J v.R) := by
  have hs := Drift.pair v.window.space le_rfl v.h.depth (schedule 0)
  exact v.variation v.h v.fit hs.1

theorem Reading.test_variation (x : ℕ → (Modes V)) (hx : Tendsto x g (𝓝 0))
    (hv : ∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) :
    let p := fun i (_ : ℤ) => Φ.letter (x i)
    ∃ h : Linked g w n V.K V.q κ st.coordinates.detector p (layers Z),
      Ray.Fits h (Jet.row C.R C.F) ∧
      Drift.Variation g (size st.coordinates.detector p (layers Z) w n) st.coordinates.detector p (layers Z) (C.words J v.R) := by
  obtain ⟨h,μ,hp⟩ := v.pair x hx hv
  have hf := (C.compares μ le_rfl h.depth).2 (z := Φ.letter ∘ x) h hp
  have hd := (Drift.pair v.window.space le_rfl h.depth μ).2 (z := Φ.letter ∘ x) h hp
  exact ⟨h,hf,v.variation h hf hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
