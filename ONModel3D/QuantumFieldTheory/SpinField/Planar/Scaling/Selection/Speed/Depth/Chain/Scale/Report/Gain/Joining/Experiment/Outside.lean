module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Unit

/-! The common coupling is the actual magnetic visit. Only the cells outside
the growing Euclidean chart require coordinate comparisons. -/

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

namespace Reading

def Outside (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily)
    (Q : FieldLaw 2) (m L : ℕ) (a : ℕ → Sample A m)
    (H : Word A m → Law A) (R : Reference.Sensor (Field 2) (Word A m))
    (D : Field 2 → Field 2) (V : Finset Site) (N : ℕ) (j : ℕ → ℕ) : Prop :=
  ∀ {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
      {π : ℕ → X → SpinConfiguration 2} {G : X → Field 2},
    Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))) →
    ∀ z ∈ V, z ∉ box N → Follow ρ a H R π (D ∘ G) z

omit [MeasurableSingletonClass A] in
theorem shared (h : Accompanies hν S p Q m L W P)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p Q c).NeBot) (hm : 0 < m)
    (hd : MeasurePreserving D (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (hs : Tendsto s atTop atTop)
    (hj : ∀ᶠ n in atTop, Tendsto (l n) atTop (Chain.axis ν S p Q m L))
    (ha : ∀ᶠ n in atTop, ∀ᶠ i in atTop, ∀ z ∈ box (s n), ∀ σ,
      ((u (n,i)).readout H).read σ z = (grouped (P (l n i)) m).read σ z)
    (he : ∀ᶠ n in atTop, Euclidean (R₀ n) D W (s n))
    (ho : ∀ᶠ n in atTop, Outside hν S Q m L (fun i => u (n,i)) H
      (R₀ n) D (T n).zone (s n) (l n)) :
    Sample.Shared u H ν (normalizedLaw Q) R₀ T := by
  intro V
  filter_upwards [hj,ha,he,ho,hs.eventually (StatisticalMechanics.eventually_subset_box V)]
    with n hn h₁ h₂ h₃ h₄
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hn
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  have hl := Spin.Joint.normalized hν hS hp hQ ht
  obtain ⟨ρ,hρ,π,G,hg⟩ := Recovery.Plane.exists_realization (ν := ν) hS hl
  refine ⟨_,_,⟨ρ,hρ⟩,π,D ∘ G,hg.mesh,hd.comp hg.field,?_⟩
  intro z hz
  by_cases h₅ : z ∈ box (s n)
  · exact center h hn hg hd.measurable h₂ h₁ h₅
  exact h₃ hg z ((mem_union.mp hz).resolve_left (fun hh => h₅ (h₄ hh))) h₅

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
