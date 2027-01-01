module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Stopped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finer

/-! The installed charts yield the unweighted limit for every finite support.
The comparisons come from the same visits as the microscopic readings. -/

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
    {u : Decoder Index A} {W : Reader A}
    {T : ℕ → Tilt (Word A m)} {s : ℕ → ℕ}
    {q : Sequence (normalizedLaw Q) (groupedReader W Δ m)} {q' : FineFamily (normalizedLaw Q) u Δ m}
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
    (d : ∀ n, Outer (normalizedLaw Q) (groupedReader W Δ m) n (s n) (T n).zone)
    (hd : ∀ n k i, Pixels.Placed m k L i (fun z hz hu => (d n z hz hu).image) J)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Uses a J)

variable (σ : SpinConfiguration 2) (h : ∀ n, (T n).Disk δ B) (ht : |τ| < δ)
local notation "u₀" => (picked (plates d hd hν hS ha D o Δ) σ P h ht)
local notation "j₀" => (fun n i => o n i+(D (n,i)+1))

open Translation.Placement (tests bundle channel view)
open Carrier.Spin.Joint (Accompanies)
variable (hx : Chosen ν S p Q L D x w P o k)
    (hstop : ∀ n i, Trigger hν S m L Δ d q q' D ε n i (o n i+(D (n,i)+1)))
    (hg : Accompanies hν S p Q m L W P)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hs : Tendsto s atTop atTop)
    (hD : ∀ᶠ n in atTop, Tendsto (fun i => D (n,i)) atTop atTop)
    (he : Tendsto ε atTop (𝓝 0))

include hx hstop hg hp hQ hc hm hΔ hs hD he

theorem priced_limit
    (hpl : Translation.Placement (normalizedLaw Q) (groupedReader W Δ m)
      (fun n => install (d n)) T)
    (hq : ∀ l, q.p l = bundle Δ m ((channel Δ r.kernel)^[l] a)) :
    Sample.Prior u₀ ν r.kernel T ∧ Whole u₀ ν r.kernel T s := by
  have hv := hx.visits h ht (plates d hd hν hS ha D o Δ) σ hs
  have hcentral : ∀ᶠ n in atTop, ∀ z ∈ box (s n), ∀ ω,
      (install (d n)).read ω z = (groupedReader W Δ m).sensor.read ω z :=
    .of_forall fun n z hz => Translation.Placement.central (d n) hz
  suffices ho : ∀ᶠ n in atTop, Outside hν S Q m L (fun i => u₀ (n,i)) r.kernel
      (install (d n)) (shrink Δ m) (T n).zone (s n) (j₀ n) from
    ⟨hv.prior hg hS hp hQ hc hm hΔ hpl hcentral ho,hv.whole hg hS hp hQ hc hm hΔ hpl hcentral ho⟩
  filter_upwards [hD] with n hn
  have hu : Tendsto (fun i => (u₀ (n,i)).depth+1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ _) hn
  intro X _ ρ _ π G hG
  exact Translation.Placement.outside (S := S) (L := L) (a := fun i => u₀ (n,i))
    (j := j₀ n) hν hΔ (d n) hq hu he (.of_forall fun i z hz hx =>
    ⟨assigned (D := D) (o := o) d hd hν hS ha σ P h ht r.kernel n i z hz hx,
      (hstop n i).1 z hz hx⟩) hG

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
