module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Label.Restart

/-! Read the chosen axis on the measured scale before evaluating any stationary comparison. -/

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

open Chain.Scale.Report.Gain.Joining.Passage (StationaryPair)

set_option maxHeartbeats 3600000 in
theorem respond [g.NeBot] (hw : C.Window J)
    (Φ : Family V.K st.coordinates.detector φ sensor src (Trace.table st.setup.orthonormalBasis.toBasis c Y₀)) (hΦ : Φ.letter 0 = V.q)
    (hT : Trace.TableData st.coordinates.drift (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) c Y₀)
    {n : ℕ} (hn : 2 ≤ n) {w₀ : ℕ → ℝ} (hu : ∀ i, 0 < w₀ i)
    (hcost : w = Radial.Measured.cost (displacement st.coordinates.detector (layers Z)) w₀ 1)
    {μ : Schedule}
    (hstat : ∀ x : ℕ → (Modes V), Tendsto x g (𝓝 0) → (∀ᶠ i in g, φ (x i) = 0) →
      Track g w V.K V.q (fun i _ => Φ.letter (x i)) κ →
      Linked g w n V.K V.q κ st.coordinates.detector (fun i _ => Φ.letter (x i)) (layers Z) ∧
        StationaryPair V.U.letter V.K hκ μ r g w n st.coordinates.detector (Φ.letter ∘ x) Z f) :
    Nonempty (C.Reading J n Φ hT) := by
  have : CompleteSpace (Modes V) := FiniteDimensional.completeSpace ℝ _
  have e : Letter.Experiment V.K st.setup.orthonormalBasis.toBasis st.coordinates.detector (MvPowerSeries.subst st.coordinates.inverse ∘
      Letter.Center.Test.words V.estimates st.setup.dynamics.Q) (Φ.letter 0) := by
    rw [hΦ]
    exact st.coordinates.experiment
  obtain ⟨⟨h,hfit⟩,hx,hd,he⟩ :=
    Label.restart Φ hΦ (C.compares μ) le_rfl hn hu hcost hstat
  obtain ⟨b,hb,ha,hq,h₀,hs,R,P,hr,hl,hK,hp,_,hex,hm,hstep⟩ :=
    Label.rows st.setup.orthonormalBasis.toBasis Φ hT.positive hT.price hT.analytic C.axis.speed hw.common le_rfl
      C.axis.lower e C.aligned h hfit hx hT.small hT.control hT.tail hT.agrees C.order hn hd he
  refine ⟨hw,hn,hΦ,h,hfit,b,hb,ha,hq,hd,he,h₀,hs,?_,R,P,hr,hl,hK,hp,hex,hm,hstep⟩
  intro x ht hv
  have ht' : Track g w V.K V.q (fun i _ => Φ.letter (x i)) κ := by
    rw (occs := .pos [1]) [← hΦ]
    exact Actual.stationary_track Φ C.axis.lower
      (fun S z => (Trace.analytic st.setup.orthonormalBasis.toBasis (c := c) hT.analytic ⟨S,z⟩).continuousAt) ht hv
  obtain ⟨h',hp'⟩ := hstat x ht (.of_forall fun i => (hv i).2) ht'
  exact ⟨h',μ,hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
