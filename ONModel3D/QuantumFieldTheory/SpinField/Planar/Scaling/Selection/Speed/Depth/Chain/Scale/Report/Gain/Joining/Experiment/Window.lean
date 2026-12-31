module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Weights

/-! On the terminal realization, each mother reads its own complete child
word. The square estimates for enclosing boxes require no translation. -/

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

namespace Reading

theorem window (h : Accompanies hν S p Q m L W P)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hg : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))))
    (z : Site) (y : Word A m) :
    Vanishes ρ (fun i ξ =>
      ((grouped (P (j i)) m).read (π i ξ) z).mass y -
      (Law.array (fun d => W.sensor.read (G ξ) (child m z d))).mass y) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box
    (univ.image (child m z))).exists
  let e : ↥(box m) ↪ ↥(box N) :=
    ⟨fun d => ⟨child m z d,hN (mem_image_of_mem _ (mem_univ _))⟩,by
      intro d e h
      exact Subtype.ext (add_left_cancel (congrArg Subtype.val h))⟩
  exact restrict (ρ := ρ)
    (f := fun i ξ l => (P (j i)).read (π i ξ) l.val)
    (g := fun ξ l => W.sensor.read (G ξ) l.val) (J := ↥(box N))
    (fun x => h hj N x hg) e y

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
