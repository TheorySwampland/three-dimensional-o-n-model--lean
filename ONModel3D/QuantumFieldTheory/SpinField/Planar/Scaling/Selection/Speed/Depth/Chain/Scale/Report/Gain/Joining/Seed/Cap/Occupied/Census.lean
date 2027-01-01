module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reversed

/-! Read the reversed table at each occupied support. A support can
contain more than one private site or have no private sites. -/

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

def deposit (d : Reversed T B μ τ) (support : Finset Site → Finset I) (u : Finset I) :=
  ∑ s ∈ T.zone.powerset with support s = u, (τ:ℂ)^s.card * d.table s

theorem restored [Fintype I] (d : Reversed T B μ τ) (support : Finset Site → Finset I)
    (hb : T.base = B.draw μ) (hp : Positive T τ) :
    T.partition τ = ∑ u, deposit d support u := by
  rw [d.restore hb hp,Translation.Reversal.evaluate]
  simp only [smul_eq_mul]
  exact (sum_fiberwise _ support _).symm

theorem by_cover [Fintype I] (G : Gas I) (p : Finset I → ℂ) :
    (∑ u, p u) = ∑ t ∈ (blocks G).families (pieces G univ), p (cover t) := by
  symm
  refine sum_bij (fun c _ => cover c) (fun _ _ => mem_univ _)
    (fun _ hc _ hd he => Subset.antisymm (Pack.included hc hd he)
      (Pack.included hd hc he.symm)) ?_ (fun _ _ => rfl)
  intro t _
  obtain ⟨c,hc,he⟩ := decompose G t
  exact ⟨c,hc.mono (subset_univ _),he⟩

def Admits (d : Reversed T B μ τ) (g : Layer V) (x : V) (support : Finset Site → Finset g.X) :=
  ∀ t ∈ g.G.families g.S, g.read (∏ i ∈ t, g.graph x i) = deposit d support (cover t)

theorem Admits.full [Fintype g.X] {d : Reversed T B μ τ} {support : Finset Site → Finset g.X}
    (h : Admits d g x support) (hb : T.base = B.draw μ) (hp : Positive T τ)
    (hg : g.S = pieces g.H univ) : g.Z x = (T.partition τ).re := by
  rw [restored d support hb hp,by_cover g.H,Layer.Z,Gas.partition,map_sum,← hg]
  exact congrArg Complex.re (sum_congr rfl h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
