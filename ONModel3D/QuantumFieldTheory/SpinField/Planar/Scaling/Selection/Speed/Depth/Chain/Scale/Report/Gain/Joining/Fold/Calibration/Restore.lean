module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Variation

/-! Evaluate graph reports on valid stationary zeros and transfer them to the original visiting sequence. -/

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

open Magnetic.Word.Contact (Reports)
open Network

variable {ι : Type} [Fintype ι] {F : Flow.Frame ι}
    {a₁ a₂ b₁ b₂ Δ' β : ℝ} {c₁ : ι → Eliminate.Label a₁ a₂ →₀ ℝ}
    {d₁ : ι → Eliminate.Label b₁ b₂ →₀ ℝ}
    {p : ℕ → ℕ → F.Tone → (Modes V) → WordJet.Direction}
    {Y : (Modes V) → Network.Table.Map F.Tone}

theorem Reading.reports [g.NeBot]
    (h : ∀ x : ℕ → (Modes V), Tendsto x g (𝓝 0) → (∀ i, ‖x i‖ ≤ Φ.radius ∧ φ (x i) = 0) →
      let q := fun s (_ : ℤ) => Φ.letter (x s)
      let y := fun s => st.coordinates.detector.read (Φ.letter (x s)) - st.coordinates.detector.read (layers Z s 0)
      Linked g w n V.K V.q κ st.coordinates.detector q (layers Z) →
      Drift.Variation g (scale y w n) st.coordinates.detector q (layers Z) (C.words J v.R) →
      Reports g y (scale y w n) F Δ' β c₁ d₁ p (Y ∘ x))
    (x : ℕ → (Modes V)) (hx : Tendsto x g (𝓝 0)) (he : ∀ᶠ i in g, φ (x i) = 0) :
    let y := fun s => st.coordinates.detector.read (Φ.letter (x s)) - st.coordinates.detector.read (layers Z s 0)
    Reports g y (scale y w n) F Δ' β c₁ d₁ p (Y ∘ x) := by
  let good (z : (Modes V)) := ‖z‖ ≤ Φ.radius ∧ φ z = 0
  let u := fun i => if good (x i) then x i else 0
  have hu (i : ℕ) : good (u i) := by
    unfold u
    split
    · assumption
    exact ⟨by simpa only [norm_zero] using Φ.positive.le,Φ.center⟩
  have hux : u =ᶠ[g] x := by
    filter_upwards [hx.norm.eventually_le_const (by simpa using Φ.positive),he] with i hi hi'
    exact ite_eq_left (show good (x i) from ⟨hi,hi'⟩)
  have ht := hx.congr' hux.symm
  obtain ⟨hl,_,hv⟩ := v.test_variation u ht hu
  have hr := h u ht hu hl hv
  intro y
  apply hr.congr
  · exact hux.mono fun i hi => congrArg
      (fun z => st.coordinates.detector.read (Φ.letter z) - st.coordinates.detector.read (layers Z i 0)) hi
  · filter_upwards [hux] with i hi
    simp only [scale,y,hi]
  exact hux.mono fun _ hi => congrArg Y hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
