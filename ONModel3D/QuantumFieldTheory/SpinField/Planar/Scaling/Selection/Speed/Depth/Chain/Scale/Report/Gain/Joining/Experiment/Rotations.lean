module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Locations
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Plate

/-! Covariance at accepted visits and price invariance give eventual physical symmetry for every fixed finite central test. -/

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
    {u : Decoder Index A} {Y : Reader (Word A m)}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {ε : ℕ → ℝ} {D : ℕ × ℕ → ℕ}

open Carrier (Reported)
open Carrier.Spin.Drive (Spans)
open Recovery.Layer.Band.Tree (grouped)
variable {ι : Type} {F : Filter ι} {κ η : ℝ} {r : Carrier.Tier.Route A (Word A m)}
    {O K : ι → ℕ} {w : ℕ → Letters A}
    {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}

open UniqueCFT.Report (Law)
variable {o k : ℕ → ℕ → ℕ} {J : Finset Index} {a : Decoder Index A}
    {τ δ B : ℝ} {x : ∀ j, Profile ν r κ η (D j)}
    (d : ∀ n, Outer (normalizedLaw Q) Y n (s n) (T n).zone)
    (hd : ∀ n k i, Pixels.Placed m k L i (fun z hz hu => (d n z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Uses a J)

open Recovery.Letter.Restart.Symmetry (Group3)
open Spherical.Atlas (Resolution)
open Selection.Letter.Packet.Field (rebase)

variable (σ : SpinConfiguration 2) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
    {β : Group3 →* Equiv.Perm A} {V : Reader A}
    {R : Resolution} {f : ℕ → Spacing} {I : ∀ n, Site → Fin (R.count n)}
local notation "u₀" => (picked (plates d hd hν hS ha D o Δ) σ P h ht)

omit [MeasurableSingletonClass A] in
set_option maxHeartbeats 900000 in
theorem rotations (H : Word A m → Law A)
    (hs : Tendsto s atTop atTop)
    (hu : ∀ ω, a.law (values tests ω) = (rebase Q c V).law ω)
    (hβ : Selection.Letter.Packet.Field.Symmetry.Covariant β V)
    (hp : ∀ n, ∀ᶠ i in atTop, Carrier.Spin.Covariant β (Carrier.reader (P (o n i))))
    (hl : ∀ n, Exchange.Locations R (f n) Δ (I n) (d n))
    (hw : ∀ g, ∀ᶠ n in atTop, Exchange.PricedCells (T n) τ β (s n) n R (I n) g)
    (g : Group3) (U : Finset Site) :
    ∀ᶠ j in (atTop.curry atTop : Filter (ℕ × ℕ)), (u₀ j).Symmetry β H g U := by
  rw [eventually_curry_iff]
  filter_upwards [hs.eventually (StatisticalMechanics.eventually_subset_box U), hw g] with n hn hm
  obtain ⟨e,hpaid,he⟩ := Exchange.Locations.action (d n) (hl n) hm
  filter_upwards [hp n] with i hi
  have houter := Exchange.transported (d n) (hd n (D (n,i)) (o n i)) hν hS ha
    e (hl n).cap he hu hβ
  exact Exchange.symmetry (R := n) (plates d hd hν hS ha D o Δ (n,i)) (P (o n i)) σ
    (h n) ht e H hi houter hpaid hn

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
