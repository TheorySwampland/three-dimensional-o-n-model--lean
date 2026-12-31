module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Window

/-! Identify centered readings on a common realization even if the trial
charts agree with the Euclidean chart only eventually. -/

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

namespace Reading

def Euclidean (R : Reference.Sensor (Field 2) (Word A m)) (D : Field 2 → Field 2)
    (W : Reader A) (N : ℕ) : Prop :=
  ∀ z ∈ box N, ∀ ω, R.read (D ω) z =
    Law.array (fun d => W.sensor.read ω (child m z d))

def Follow (ρ : Measure X) (a : ℕ → Sample A m) (H : Word A m → Law A)
    (R : Reference.Sensor (Field 2) (Word A m))
    (π : ℕ → X → SpinConfiguration 2) (G : X → Field 2) (z : Site) :=
  ∀ x : Word A m, Vanishes ρ (fun j ξ =>
    (((a j).readout H).read (π j ξ) z).mass x - (R.read (G ξ) z).mass x)

omit [MeasurableSingletonClass A] [MeasurableSpace A] [Nonempty A] in
private theorem read_test {Y : Type} [MeasurableSpace Y]
    (R : Reference.Sensor Y (Word A m)) {g : X → Y} (hg : Measurable g) (z : Site) (x : Word A m) :
    Integrable (fun ξ => (R.read (g ξ) z).mass x) ρ := by
  refine Integrable.of_bound ((R.measurable z x).comp hg).aestronglyMeasurable 1 ?_
  refine ae_of_all _ fun ξ => ?_
  rw [Real.norm_of_nonneg (Law.positive ..).le]
  exact Law.le_one _ _

omit [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem center (h : Accompanies hν S p Q m L W P)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hg : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))))
    (hD : Measurable D) (hr : Euclidean R D W N)
    (ha : ∀ᶠ i in atTop, ∀ z ∈ box N, ∀ σ,
      ((a i).readout H).read σ z = (grouped (P (j i)) m).read σ z)
    {z : Site} (hz : z ∈ box N) : Follow ρ a H R π (D ∘ G) z := by
  intro x
  refine ⟨fun i => (read_test ((a i).readout H) (hg.mesh i).measurable z x).sub
    (read_test R (hD.comp hg.field.measurable) z x),?_⟩
  refine (window h hj hg z x).2.congr' ?_
  filter_upwards [ha] with i hi
  exact integral_congr_ae (.of_forall fun ξ => by simp only [hi z hz,Function.comp_apply,hr z hz])

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
