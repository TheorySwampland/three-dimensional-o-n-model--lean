module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Station

/-! Keep the accepted sensors and their common atom floor with the actual channel and the unweighted stationary magnetic template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Field.Radial (System)
open Carrier.Spin.Joint (Accompanies)
open scoped Classical Topology

open Recovery.Layer.Band.Tree (grouped)

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {β : Group3 →* Equiv.Perm A} {V W : Reader A} {K : Channel (width m) A}
    {κ η τ δ B : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {w : ℕ → Letters A} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

variable {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}

structure Visits (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (c : Spacing) (L : ℕ)
    (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (V W : Reader A)
    (r : Carrier.Tier.Route A (Word A m)) (w : ℕ → Letters A) (κ η : ℝ) where
  probes : Reading.Probes Q c Δ β K V W
  kernel : r.kernel = Meet.Terminal.rule probes.rule 0
  sensor : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)
  joint : Accompanies hν S p Q m L W sensor
  turns : ∀ i, Carrier.Spin.Covariant β (Carrier.reader (sensor i))
  reported : ∀ᶠ i in Chain.axis ν S p Q m L, Carrier.Reported ν (w i) (sensor i) κ η
  steps : ∀ᶠ i in Chain.axis ν S p Q m L,
    sensor (i+1) = Carrier.Tier.coarse (grouped (sensor i) m) r.kernel ∧
      r.Valid (grouped (sensor i) m) η

theorem Visits.decrease (a : Visits hν S p Q Δ c L β K V W r w κ η)
    {κ' : ℝ} (h : 0 < κ') (h' : κ' ≤ κ) :
    Nonempty (Visits hν S p Q Δ c L β K V W r w κ' η) :=
  ⟨⟨a.probes,a.kernel,a.sensor,a.joint,a.turns,
    a.reported.mono (fun _ hi => Carrier.Tier.reported_mono hi h h' le_rfl),a.steps⟩⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
