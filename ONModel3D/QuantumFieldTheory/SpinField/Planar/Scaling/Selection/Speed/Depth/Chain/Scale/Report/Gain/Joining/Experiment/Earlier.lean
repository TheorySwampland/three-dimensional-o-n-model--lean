module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink

/-! Take the limit over the complete layout at a fixed distance below the
priced row, using the same physical realization at that distance. -/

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

variable [Nonempty A] {V : Finset Site} {a : ℕ → Sample A m}
    {H : Word A m → Law A} {R : Reference.Sensor (Field 2) A}
    {N n : ℕ} {D : Field 2 → Field 2}
local notation "Check" => Stress.Fixed.Gap.Report.Test

namespace Reading

open Translation.Placement (ancestor ancestor_child)
variable {k : ℕ} {Δ : ℝ} {c : Spacing}

def External (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (Q : FieldLaw 2) (m L : ℕ) (a : ℕ → Sample A m)
    (H : Word A m → Law A) (R : Reference.Sensor (Field 2) A)
    (D : Field 2 → Field 2) (V : Finset Site) (N k : ℕ) (j : ℕ → ℕ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2},
    Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))) →
    ∀ z ∈ V, ancestor m (k+1) z ∉ box N →
      ∀ d, AtPoint ρ a H (k+1) R π (D ∘ G) (child m z d)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

def InnerLimit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Q : FieldLaw 2) (a : ℕ → Sample A m) (H : Word A m → Law A)
    (R : Reference.Sensor (Field 2) A) (V : Finset Site) (k : ℕ) : Prop :=
  ∀ x : ↥V → Word A m,
  Tendsto (fun i => ∫ σ, ∏ z : ↥V, ∏ d,
    ((a i).rawReader H (k+1) σ (child m z.val d)).mass (x z d) ∂ν.toMeasure)
    atTop (𝓝 (entries ((regroup R m).draw (normalizedLaw Q)) V x))

theorem inner_limit (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m) (hΔ : Stress.ConformalLaw Q Δ)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (ha : ∀ᶠ i in atTop, ∀ z, ancestor m (k+1) z ∈ box N → ∀ d σ,
      (a i).rawReader H (k+1) σ (child m z d) = (P (j i)).read σ (child m z d))
    (he : ∀ z, ancestor m (k+2) z ∈ box N → ∀ ω,
      R.read ((shrink Δ m)^[k+2] ω) z = W.sensor.read ω z)
    (ho : External hν S Q m L a H R ((shrink Δ m)^[k+2]) V N k j) :
    InnerLimit ν Q a H R V k := by
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hj
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  have hl := Spin.Joint.normalized hν hS hp hQ ht
  obtain ⟨ρ,hρ,π,G,hg⟩ := Recovery.Plane.exists_realization (ν := ν) hS hl
  have hd := (preserving hΔ m).iterate (k+2)
  intro x
  refine retained hg.mesh (hd.comp hg.field) ?_ x
  intro z hz d
  by_cases h₁ : ancestor m (k+1) z ∈ box N
  · exact at_point h hj hg hd.measurable (child m z d) (ha.mono fun _ hi => hi z h₁ d)
      (he _ (by rw [ancestor_child]; exact h₁))
  exact ho hg z hz h₁ d

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
