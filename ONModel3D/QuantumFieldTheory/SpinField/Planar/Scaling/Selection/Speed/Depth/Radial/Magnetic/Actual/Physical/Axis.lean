module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Charge

/-! The physical measurement is uniformly charged along the chosen
axis. Every expanding interval in that axis inherits this estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Spin (Stage Reads Admissible)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (Measurement Entry Recorded Active chain)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
open Critical Stress
open Selection.Network.Height.Window (readings inner outer synth)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (layout)
open ContinuousLinearMap (adjoint)
open scoped Topology RealInnerProductSpace

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {m : ℕ} {ν : ProbabilityMeasure Ω} {U : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {q : ℕ → Letters A} {Y : Measurement I ν U β q}
    {a n : ℕ}

def Bounded (Y : Measurement I ν U β q) (l : Filter ℕ) (B : ℝ) : Prop :=
  ∀ᶠ j in l, Source.Charge ν (width (Y.ℓ j)) B (Y.low j) (Y.coef j)

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem Bounded.charged {l : Filter ℕ} {B : ℝ} {ι : Type} {G : Filter ι} {a K : ι → ℕ}
    (h : Bounded Y l B) (hs : Spin.Drive.Spans l G a K) :
    ∀ᶠ s in G, Charged Y (a s) (3*K s+1) B :=
  (hs _ h).mono fun _ h i hi => h i hi.le

variable {Q : FieldLaw 2} {Δ r : ℝ} {p : RealTest} {S : LatticeFamily}
    {L : ℕ} {R c : Spacing} [FiniteDimensional ℝ (low Q Δ r)]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i))
    (e : OrthonormalBasis I ℝ (low Q Δ r)) (F : I → readings (chamber 0 c))
    (Z : I → readings (remote 0 unit)) {κ C δ η : ℝ}

omit [MeasurableSingletonClass A] in
theorem bounded (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (v : Radial.System Q Δ) (hm : 1 ≤ m) (hc : c.val ≤ R.val) (hc₁ : c.val ≤ 1)
    (hclose : ‖(adjoint (synth e (Selection.Network.Height.Window.outer v ∘ Z))).comp
      (synth e (Selection.Network.Height.Window.inner v hc₁ ∘ F))-1‖ ≤ 1/4)
    (hκ : 0 < κ) (hC : 0 < C) :
    ∃ B > (0:ℝ), Bounded (layout hν hS U β q P e F Z R hκ hC δ η) (Chain.axis ν S p Q m L) B := by
  have := Spin.Signal.axis_countable (Q := Q) (L := L) hν hS hp hm
  obtain ⟨B,hB,h⟩ := Source.charge_limit e hν hS R v hc hc₁ F Z hclose
  let W := layout hν hS U β q P e F Z R hκ hC δ η
  let T := {j : ℕ | Source.Charge ν (width (W.ℓ j)) B (W.low j) (W.coef j)}
  have hu : Tendsto id (Chain.axis ν S p Q m L) (principal T) := by
    apply tendsto_of_seq_tendsto
    intro j hj
    have hz := Spin.Signal.axis_sequence hν hS hp hQ v hm R (a := j) (i := fun _ => 0) hj
    exact tendsto_principal.mpr (h _ hz.large (hz.axial hν hS hp hQ))
  exact ⟨B,hB,tendsto_principal.mp hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical
