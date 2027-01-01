module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Trigger

/-! First choose the finite geometry and restart depths. Then take the
accepted window which pays for all the required conditional probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Smooth.Exterior
open Recovery.Smooth.Exterior.Ball (values)
open Translation (Tilt)
open Translation.Placement
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {p : RealTest} {c : Spacing} {m L : ℕ} {Δ : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}
    {u : Decoder Index A} {Y : Reader (Word A m)}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone}
    {q : Sequence (normalizedLaw Q) Y} {q' : FineFamily (normalizedLaw Q) u Δ m}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

open Carrier (Reported)
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped)
variable {ι : Type} {F : Filter ι} {κ η : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {O K : ι → ℕ} {w : ℕ → Letters A}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

theorem stopped [F.NeBot] [(Chain.axis ν S p Q m L).IsCountablyGenerated]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (ha : Spans (Chain.axis ν S p Q m L) F O K) (hK : Tendsto K F atTop)
    (hr : ∀ᶠ i in Chain.axis ν S p Q m L, Reported ν (w i) (P i) κ η)
    (hs : ∀ᶠ i in Chain.axis ν S p Q m L,
      P (i+1) = Carrier.Tier.coarse (grouped (P i) m) r.kernel ∧ r.Valid (grouped (P i) m) η)
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (q : Sequence (normalizedLaw Q) Y) (q' : FineFamily (normalizedLaw Q) u Δ m)
    (D : ℕ × ℕ → ℕ) (he : ∀ i, 0 < ε i) :
    ∃ (o k : ℕ → ℕ → ℕ) (x : ∀ j, Profile ν r κ η (D j)),
      Chosen ν S p Q L D x w P o k ∧
      ∀ n i, Trigger hν S m L Δ d q q' D ε n i (o n i+(D (n,i)+1)) :=
  choose ha hK hr hs D (trigger hν hS hp hQ hc hm hΔ d q q' D he)

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
