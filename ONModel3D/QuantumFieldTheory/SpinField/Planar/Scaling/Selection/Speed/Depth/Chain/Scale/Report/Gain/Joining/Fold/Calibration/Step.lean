module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Axis

/-! Read the physical step, the matching center and the adjacent detector on the original axis. -/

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

open Chain.Scale.Report.Gain.Carrier.Spin.Drive (ValidStep)
open Chain.Scale.Report.Gain.Carrier.Balance.Phase (schedule)

include C

theorem order : g ≤ atTop :=
  (C.data (schedule 0)).order

theorem valid :
    ∀ᶠ i in g, ValidStep ν V.interior r κ δ (Z i) (Z (i+1)) :=
  (C.data (schedule 0)).valid

theorem push : ∀ᶠ i in g, V.K.push (Z i) = Z (i+1) := by
  obtain ⟨_,_,_,_,h⟩ := (C.data (schedule 0)).backing.stage 1 le_rfl
  exact h.mono fun _ hi => hi.push

theorem middle :
    ∀ᶠ s in g, chain Z (C.a s) (C.R s) = layers Z s 0 :=
  Jet.middle C.geometry

theorem steps {η : ℝ} (he : δ ≤ η) :
    ∀ᶠ s in g, ∀ i < 2*C.R s, Update.Ring.Step ν V.interior
      (chain Z (C.a s) i) (chain Z (C.a s) (i+1)) η :=
  Jet.steps C.geometry C.hh (C.data (schedule 0)).backing.coarse he

theorem reliable : Integrability.Reliable g Z (Jet.row C.R C.F) := by
  obtain ⟨η,_,_,_,hη,_,_,_,hR,_⟩ := C.traced.strong.admits.1
  exact Integrability.center (V := V) (w := w) (hκ := hκ) (D := st.coordinates.detector)
    ⟨ν,hν,ε,δ,η,C.W.N,C.R,C.a,C.W.sites,(fun s i => C.hz _),C.hh,
      lower C.geometry (le_trans (le_max_right ..) (le_max_right ..)),C.traced.strong,
      C.omitted,C.positive,hR,C.steps hη,C.u,C.b,C.ρ,C.Y,C.F,C.series,rfl⟩

theorem axis_bound [FiniteDimensional ℝ (Modes V)] (d : ℕ) :
    ∃ B : ℝ, ∀ᶠ s in g, ∀ x : Modes V, ‖x‖ ≤ 1 →
      ‖Overlap.axis st.coordinates.detector C.R C.F s d (fun _ => x)‖ ≤ B :=
  Overlap.axis_bound C.series (C.geometry.hr.eventually_ge_atTop 1) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Bridge.Calibration
end
