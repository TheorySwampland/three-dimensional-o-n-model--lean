module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Charted

/-! Any two locations of a real measured tilt have the same signed price, including two points in distinct charts. -/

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

open Spherical.Atlas (Resolution origin)
open Carrier.Spin (carryWord)
open Recovery.Letter.Restart.Symmetry (digit)
open Domain (zone label moved Region)
open Reading (groupedReader Panel Coupling)

variable {R : Resolution} {f : ℕ → Spacing}
    (b : Visits hν S p Q Δ c L β K V W r w κ η)
    (z : Region Q W Δ m b.probes.final R s f)
    {h : ∀ n, (T n).Disk δ B} {ht : |τ| < δ}
    (σ : SpinConfiguration 2)


def Rotating (T : ℕ → Tilt (Word A m)) (β : Group3 →* Equiv.Perm A) (τ : ℝ) : Prop :=
  ∀ g : Group3, ∀ᶠ n in atTop, ∀ x ∈ (T n).zone, ∀ y ∈ (T n).zone, ∀ w,
    (T n).u x (carryWord β g m w) τ = (T n).u y w τ

theorem Visits.rotating (hz : ∀ n, (T n).zone = Domain.zone R n (s n) (f n))
    (hb : ∀ n, (T n).base = (z.read n).draw (normalizedLaw Q))
    (hr : Rotating T β τ) : Charted b z T τ := by
  refine ⟨hz,hb,fun g => ?_,fun g => ?_⟩
  · filter_upwards [hr g] with n hn i w
    have hc : box (s n) ⊆ (T n).zone := by rw [hz]; exact Domain.central ..
    rw [hn _ (hc (digit g.1 (s n) i).property) _ (hc i.property) w]
  filter_upwards [hr g] with n hn k hk w
  have hv : Domain.zone R n (s n) (f n) ⊆ (T n).zone := (hz n).ge
  exact congrArg (fun a : ℂ => (1+a).re)
    (hn _ (hv (Domain.included (Domain.beyond g hk))) _ (hv (Domain.included hk)) w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
