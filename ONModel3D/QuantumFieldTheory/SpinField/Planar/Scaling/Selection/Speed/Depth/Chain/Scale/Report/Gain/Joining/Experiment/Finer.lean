module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Window

/-! Read one finer cell and combine the resulting estimates over a finite
set of complete subtrees without changing the coupling. -/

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

def regroup (R : Reference.Sensor (Field 2) A) (m : ℕ) :
    Reference.Sensor (Field 2) (Word A m) where
  read ω z := Law.array (fun d => R.read ω (child m z d))
  measurable z x := Finset.measurable_fun_prod _ fun d _ => R.measurable (child m z d) (x d)

omit [Nonempty A] in
theorem point (h : Accompanies hν S p Q m L W P)
    (hj : Tendsto j atTop (Chain.axis ν S p Q m L))
    (hg : Realization ρ ν.toMeasure (normalizedLaw Q) π G
      (fun i => field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L (j i)))))
    (z : Site) (x : A) :
    Recovery.Separation.Transfer.Vanishes ρ (fun i ξ =>
      ((P (j i)).read (π i ξ) z).mass x - (W.sensor.read (G ξ) z).mass x) := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box {z}).exists
  let e : Unit ↪ ↥(box N) := ⟨fun _ => ⟨z,hN (Finset.mem_singleton_self _)⟩,
    fun _ _ _ => Subsingleton.elim ..⟩
  have he := restrict (ρ := ρ) (J := ↥(box N))
    (f := fun i ξ l => (P (j i)).read (π i ξ) l.val)
    (g := fun ξ l => W.sensor.read (G ξ) l.val)
    (fun y => h hj N y hg) e (fun _ => x)
  have ha (p : ↥(box N) → Law A) : (Law.array (p ∘ e)).mass (fun _ => x) =
      (p ⟨z,hN (Finset.mem_singleton_self _)⟩).mass x := by
    change (∏ i : Unit, (p (e i)).mass x) = _
    rw [Fintype.prod_unique]
    rfl
  simp only [ha] at he
  exact he

def AtPoint (ρ : Measure X) (a : ℕ → Sample A m) (H : Word A m → Law A) (n : ℕ)
    (R : Reference.Sensor (Field 2) A)
    (π : ℕ → X → SpinConfiguration 2) (G : X → Field 2) (z : Site) :=
  ∀ x : A, Recovery.Separation.Transfer.Vanishes ρ (fun j ξ =>
    ((a j).rawReader H n (π j ξ) z).mass x - (R.read (G ξ) z).mass x)

theorem raw_test (a : Sample A m) (H : Word A m → Law A) (n : ℕ) (z : Site) (x : A) :
    Check (fun σ => (a.rawReader H n σ z).mass x) 1 := by
  refine ⟨a.raw_measurable H n z x,fun _ => ?_⟩
  rw [abs_of_pos (Law.positive ..)]
  exact Law.le_one _ _

omit [Nonempty A] in
theorem fine_test (R : Reference.Sensor (Field 2) A) (z : Site) (x : A) :
    Check (fun ω => (R.read ω z).mass x) 1 := by
  refine ⟨R.measurable z x,fun _ => ?_⟩
  rw [abs_of_pos (Law.positive ..)]
  exact Law.le_one _ _

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
