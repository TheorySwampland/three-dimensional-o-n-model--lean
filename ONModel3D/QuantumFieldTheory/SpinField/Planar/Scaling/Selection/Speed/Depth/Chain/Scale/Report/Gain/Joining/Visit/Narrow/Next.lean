module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Correction

/-! The measured letter displacement controls the next observed cost.
Only its own jet and the time allowance are used for this estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading

open Filter Asymptotics Reference MeasureTheory NonGaussian Critical
open Recovery.Letter (Word)
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Update (Layers)
open Layer (displacement)
open scoped Classical Topology Chain.Scale.Nearby
variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {V : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {st : Stationary V}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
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
    (h : C.Reading J n Φ hT)

include h in
theorem next {G : ℝ → ℝ} {β s₀ ℓ : ℝ}
    (hw : w = Measured.cost (displacement st.coordinates.detector (layers Z)) (Speed.cost G β s₀ ℓ) 1)
    (hG : Envelope G ℓ) (hℓ : 0 < ℓ) (hβ : 0 < β) :
    (fun s => w (s+1)) =O[g] w := by
  have hu : ∀ i, 0 < Speed.cost G β s₀ ℓ i :=
    fun _ => add_pos_of_nonneg_of_pos (hG.nonneg _) (error_pos _ _)
  have hd := h.bound.trans_tendsto C.axis.speed.zero
  obtain ⟨hb,ho,_,_,_,ha⟩ := h.measured
  rw [hw]
  apply Chain.Scale.Cap.next hu ((hG.tendsto_cost s₀ hℓ hβ).mono_left C.order) hd Nat.one_pos
    ((hG.next_cost s₀ hℓ hβ).mono C.order)
  exact ⟨_,hb,ho,by rw [← hw]; exact ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration.Reading
