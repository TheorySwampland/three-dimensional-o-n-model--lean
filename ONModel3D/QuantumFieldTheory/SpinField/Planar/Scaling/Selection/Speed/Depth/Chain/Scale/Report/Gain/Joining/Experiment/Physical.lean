module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen

/-! The accepted spans produce the actual microscopic probabilities in all
central cells. The remaining assumption concerns only the remote charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child grouped)
open Recovery.Separation.Transfer (Vanishes Square)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {X : Type} [MeasurableSpace X] {ρ : Measure X}
    {A : Type} [Fintype A] {I J : Type} [Fintype I] [Fintype J]


open Critical NonGaussian
open Carrier.Spin.Joint (Accompanies)
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Plane (Realization)
open Recovery.Strong.Mesh (field)

variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest} {L m : ℕ}
    {W : Reader A} {hν : IsFreeBoundaryState betaChi ν}
    {P : ∀ i, Sensor A 0 (Chain.radius m L i)}
    {j : ℕ → ℕ} {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2}

open Translation (Tilt)
open Carrier.Spin.Drive (Spans)
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {H : Word A m → Law A} {D : Field 2 → Field 2} {a : ℕ → Sample A m}
    {R : Reference.Sensor (Field 2) (Word A m)} {V : Finset Site} {N : ℕ}

variable {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}
    {R₀ : ℕ → Reference.Sensor (Field 2) (Word A m)} {s : ℕ → ℕ}
    {l : ℕ → ℕ → ℕ} {c : Spacing}

open Profile (Aligned Local stop)
variable {r : Tier.Route A (Word A m)} {κ η Δ : ℝ} {w : ℕ → Letters A}
    {y : ∀ j, Profile ν r κ η (u j).depth}
    {o v k t : ℕ → ℕ → ℕ}

namespace Reading

def indices (o v : ℕ → ℕ → ℕ) (u : ℕ × ℕ → Sample A m) (n : ℕ) :=
  stop (o n) (v n) (fun i => u (n,i))

structure Visits (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (Q : FieldLaw 2) (L : ℕ) (u : ℕ × ℕ → Sample A m)
    (y : ∀ j, Profile ν r κ η (u j).depth)
    (w : ℕ → Letters A) (P : ∀ i, Sensor A 0 (Chain.radius m L i))
    (o v k t : ℕ → ℕ → ℕ) (s : ℕ → ℕ) : Prop where
  grows : Tendsto s atTop atTop
  steps : ∀ᶠ i in Chain.axis ν S p Q m L, P (i+1) = Tier.coarse (grouped (P i) m) r.kernel
  spans : ∀ᶠ n in atTop, Spans (Chain.axis ν S p Q m L) atTop (o n) (k n)
  room : ∀ᶠ n in atTop, ∀ᶠ i in atTop, v n i+(u (n,i)).depth+1 ≤ 3*k n i+1
  localBox : ∀ᶠ n in atTop, ∀ᶠ i in atTop, Local (u (n,i)) (y (n,i)) (s n)
  aligned : ∀ᶠ n in atTop, ∀ᶠ i in atTop,
    Aligned w P (y (n,i)) (o n i+v n i) (t n i)

theorem Visits.prior (hv : Visits ν S p Q L u y w P o v k t s)
    (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (ha : Translation.Placement (normalizedLaw Q) (groupedReader W Δ m) R₀ T)
    (he : ∀ᶠ n in atTop, ∀ z ∈ box (s n), ∀ ω,
      (R₀ n).read ω z = (groupedReader W Δ m).sensor.read ω z)
    (ho : ∀ᶠ n in atTop, Outside hν S Q m L (fun i => u (n,i)) r.kernel
      (R₀ n) (shrink Δ m) (T n).zone (s n) (indices o v u n)) :
    Sample.Prior u ν r.kernel T := by
  refine (shared h hS hp hQ hc hm (preserving hΔ m) hv.grows ?_ ?_
    (he.mono fun _ hn => euclidean hn) ho).prior ha
  · filter_upwards [hv.spans,hv.room] with n hn hn'
    exact Profile.stop_tendsto (u := fun i => u (n,i)) hn hn'
  filter_upwards [hv.spans,hv.room,hv.localBox,hv.aligned] with n hn hr hh hx
  exact Profile.cut_read (u := fun i => u (n,i)) (c := fun i => y (n,i))
    hn hv.steps hr hx hh

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
