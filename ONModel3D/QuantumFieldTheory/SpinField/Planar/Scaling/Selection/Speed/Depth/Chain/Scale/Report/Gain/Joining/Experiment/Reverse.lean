module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Earlier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Physical

/-! After fixing the outer volume, every fixed earlier layer is still in the
accepted interval. The outer cutoff need not depend on that layer. -/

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


open Translation.Placement (ancestor)

omit [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem earlier_index {F : Filter ℕ} {o v k : ℕ → ℕ}
    (h : Spans F atTop o k) (ht : ∀ᶠ i in atTop, v i+(a i).depth+1 ≤ 3*k i+1)
    (hd : Tendsto (fun i => (a i).depth) atTop atTop) (b : ℕ) :
    Tendsto (fun i => stop o v a i - (b+1)) atTop F := by
  refine tendsto_def.mpr fun S hS => ?_
  filter_upwards [h (· ∈ S) hS,ht,hd.eventually (eventually_ge_atTop b)] with i hi hj hh
  change stop o v a i - (b+1) ∈ S
  rw [show stop o v a i - (b+1) = o i + (v i + ((a i).depth-b)) by unfold stop; omega]
  exact hi _ (by omega)

theorem Visits.all_inner (hv : Visits ν S p Q L u y w P o v k t s)
    (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hd : ∀ᶠ n in atTop, Tendsto (fun i => (u (n,i)).depth) atTop atTop) :
    ∀ᶠ n in atTop, ∀ (b : ℕ) (V : Finset Site) (R : Reference.Sensor (Field 2) A),
      (∀ z, ancestor m (b+2) z ∈ box (s n) → ∀ ω,
        R.read ((shrink Δ m)^[b+2] ω) z = W.sensor.read ω z) →
      External hν S Q m L (fun i => u (n,i)) r.kernel R ((shrink Δ m)^[b+2])
        V (s n) b (fun i => indices o v u n i - (b+1)) →
      InnerLimit ν Q (fun i => u (n,i)) r.kernel R V b := by
  filter_upwards [hv.spans,hv.room,hv.localBox,hv.aligned,hd] with n hn hr hi hx hd'
  intro b V R he ho
  exact inner_limit h hS hp hQ hc hm hΔ
    (earlier_index (a := fun i => u (n,i)) hn hr hd' b)
    (Profile.earlier (u := fun i => u (n,i)) (c := fun i => y (n,i))
      hn hv.steps hr hx hi (hd'.eventually (eventually_ge_atTop (b+1)))) he ho

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
