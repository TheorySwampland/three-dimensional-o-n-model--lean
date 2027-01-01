module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Visits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.JointPanel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.PricesTurn

/-! Realize the chosen physical chart on a diagonal of increasing depths. The same realization carries the unweighted field required by the density bound. -/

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

structure Charted (z : Region Q W Δ m b.probes.final R s f) (T : ℕ → Tilt (Word A m)) (τ : ℝ) :
    Prop where
  zone : ∀ n, (T n).zone = Domain.zone R n (s n) (f n)
  base : ∀ n, (T n).base = (z.read n).draw (normalizedLaw Q)
  inside : ∀ g, ∀ᶠ n in atTop, ∀ i : ↥(box (s n)), ∀ x,
    (1+(T n).u (digit g.1 (s n) i).val (carryWord β g m x) τ).re =
      (1+(T n).u i.val x τ).re
  outside : ∀ g, ∀ᶠ n in atTop, ∀ k : Fin (R.count n), Beyond R n (s n) k (f n) origin →
    ∀ x, (1+(T n).u (label (s n) (moved (R := R) (n := n) g k)) (carryWord β g m x) τ).re =
      (1+(T n).u (label (s n) k) x τ).re

theorem Visits.charted [(Chain.axis ν S p Q m L).NeBot] (hs : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (sy : System Q Δ) (hW : Meet.Restart.Tight W)
    (hr : Tendsto s atTop atTop) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
    (hy : Charted b z T τ) :
    ∃ (a : ℕ × ℕ → Pixels A) (x : ∀ j : ℕ × ℕ, Profile ν r κ η j.2),
      Panel ν L β r κ η (z.adjust hy.zone) b.probes.final σ h ht Prod.snd a x ∧
      Coupling hν S p Q L Δ (Pixels.samples a σ h ht s Prod.snd) x z.read
        (fun n => (T n).zone ∪ box (s n)) := by
  have hw (g : Group3) : ∀ᶠ n in atTop, Exchange.PricedCells (T n) τ β (s n) n R
      (Domain.index R n (s n)) g := by
    filter_upwards [hy.inside g,hy.outside g] with n hi ho
    exact Domain.prices (hy.zone n) hi ho
  obtain ⟨a,x,hp',hc'⟩ := Reading.joint_panel (D := Prod.snd) (z.adjust hy.zone) σ h ht
    hν hs hp hQ hc hm sy b.reported b.steps b.joint b.turns b.probes b.kernel hr
    (.of_forall fun _ => tendsto_id) (z.placement hy.zone hr hW hy.base)
    (z.placed_adjust hy.zone) hw
  refine ⟨a,x,hp',?_⟩
  have he : (fun n => install (z.adjust hy.zone n)) = z.read := funext (z.install_adjust hy.zone)
  rw [he] at hc'
  exact hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
