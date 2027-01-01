module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Census

/-! In a collar contribution each side has its own occupied support.
The side flags retain that distinction when comparing with the reversal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Network Network.Flow
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic (N)
open Translation (Tilt Positive)
open Translation.Reversal (evaluate)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt A} {τ : ℝ} {μ : FieldLaw 2} {B : Sensor (Field 2) A}

open Spherical.Pressure (Layer)
variable {I : Type} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} {x : V} {J : Type} {S : Finset J} {c : J → Cluster V g}

abbrev FamilyAt (I : Type) := Finset (Finset I)

def Cluster.stamp (u : Finset (Bool × I)) (s t : FamilyAt I) :=
  u ∪ (cover s).image (fun i => (true,i)) ∪ (cover t).image (fun i => (false,i))

def Cluster.piece (c : Cluster V g) (x : V) (s t : FamilyAt g.X) :=
  c.read (∏ i ∈ s, g.graph x i) (∏ i ∈ t, g.graph x i)

def Cluster.part (c : Cluster V g) (x : V) (u r : Finset (Bool × g.X)) :=
  ∑ s ∈ g.G.families c.left.domain, ∑ t ∈ g.G.families c.right.domain,
    if Cluster.stamp u s t = r then c.piece x s t else 0

theorem Cluster.summed [Fintype g.X] (c : Cluster V g) (x : V)
    (u : Finset (Bool × g.X)) :
    ∑ r, c.part x u r = c.value x := by
  rw [Cluster.value,partition,partition,Gas.partition,Gas.partition,map_sum c.read,
    LinearMap.sum_apply]
  unfold Cluster.part
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm,map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]
  rfl

def Registers (d : Reversed T B μ τ) (x : V) (S : Finset J) (c : J → Cluster V g)
    (roots : J → Finset (Bool × g.X)) (support : Finset Site → Finset (Bool × g.X)) :=
  ∀ r, deposit d support r = ∑ j ∈ S, (c j).part x (roots j) r

theorem Registers.join [Fintype g.X] {d : Reversed T B μ τ}
    {roots : J → Finset (Bool × g.X)} {support : Finset Site → Finset (Bool × g.X)}
    (h : Registers d x S c roots support) (hb : T.base = B.draw μ) (hp : Positive T τ) :
    ((T.partition τ).re : ℂ) = ∑ j ∈ S, (c j).value x := by
  have hr : T.partition τ = (Reflect.Readout.expect T.base (Translation.weight T τ):ℂ) := by
    simp only [Translation.Tilt.partition,Translation.scan,hp.real,integral_complex_ofReal,
      Reflect.Readout.expect]
  rw [hr,Complex.ofReal_re,← hr,restored d support hb hp]
  refine (sum_congr rfl fun r _ => h r).trans ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => (c j).summed x _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
