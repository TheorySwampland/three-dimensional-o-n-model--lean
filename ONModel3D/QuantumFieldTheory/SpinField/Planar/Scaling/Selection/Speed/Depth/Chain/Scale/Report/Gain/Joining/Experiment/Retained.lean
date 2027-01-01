module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Finer

/-! The finite product limit after removing the last few original layers
uses the same spin state and all the original letters below the cut. -/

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

theorem at_point (h : Accompanies hν S p Q m L W P)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hg : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))))
    (hD : Measurable D) (z : Site)
    (he : ∀ᶠ i in atTop, ∀ σ, (a i).rawReader H n σ z = (P (j i)).read σ z)
    (hr : ∀ ω, R.read (D ω) z = W.sensor.read ω z) :
    AtPoint ρ a H n R π (D ∘ G) z := by
  intro x
  refine ⟨fun i => (((raw_test (a i) H n z x).comp (hg.mesh i).measurable).integrable ρ).sub
    (((fine_test R z x).comp (hD.comp hg.field.measurable)).integrable ρ),?_⟩
  refine (point h hj hg z x).2.congr' ?_
  filter_upwards [he] with i hi
  exact integral_congr_ae (.of_forall fun ξ => by simp only [hi,Function.comp_apply,hr])

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem retained (hπ : ∀ i, MeasurePreserving (π i) ρ ν.toMeasure)
    (hG : MeasurePreserving G ρ Q.toMeasure)
    (h : ∀ z ∈ V, ∀ d, AtPoint ρ a H n R π G (child m z d))
    (x : ↥V → Word A m) :
    Tendsto (fun i => ∫ σ, ∏ z : ↥V, ∏ d,
      ((a i).rawReader H n σ (child m z.val d)).mass (x z d) ∂ν.toMeasure)
      atTop (𝓝 (entries ((regroup R m).draw Q) V x)) := by
  rw [Reference.Sensor.draw_entries]
  have hh := product (ρ := ⟨ρ,inferInstance⟩) (I := ↥V × ↥(box m))
    (μ := ν) (ν := Q) hπ hG
    (fun z i => raw_test (a i) H n (child m z.1.val z.2) (x z.1 z.2))
    (fun z => fine_test R (child m z.1.val z.2) (x z.1 z.2))
    (fun z => h _ z.1.property z.2 (x z.1 z.2))
  simp only [Fintype.prod_prod_type] at hh
  exact hh

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
