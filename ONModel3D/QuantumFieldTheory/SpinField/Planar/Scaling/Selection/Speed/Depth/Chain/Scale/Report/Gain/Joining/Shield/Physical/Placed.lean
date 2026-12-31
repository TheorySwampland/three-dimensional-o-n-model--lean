module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Children
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sensor

/-! Identify the daughter law of a complete placed tree with the
grouped sensor at its natural resolution. The output channel is
the exact uncorrected channel on the whole subtree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Balance (Image attach attach_mean)
open Layer.Sensor (parent)
open LayerBridge.Exterior (read)

attribute [local instance 2000] indexDecidable

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : ↥L.nodes}
    {η : Pattern 2 L.region}

open Recovery.Letter (Sensor)
open Recovery.Layer.Band.Tree (iterate grouped child)
open Experiment (Placed)

variable {ℓ i : ℕ} {y : Site} {D : Sensor B 0 ℓ} {H : Word B m → Law B}

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem at_leaf (h : Placed r H D 0 y) (hy : (0,y) ∈ L.nodes) (σ : SpinConfiguration 2) :
    daughterLaw H r (read L.region σ) ⟨(0,y),hy⟩ = (grouped D m).read σ y := by
  cases h with
  | leaf hz he =>
    simp only [daughterLaw,Experiment.Rows.start,dite_eq_left hz,he]
    rfl

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem at_parent (h : Placed r H D (i+1) y) (hy : (i+1,y) ∈ L.nodes)
    (σ : SpinConfiguration 2) :
    daughterLaw H r (read L.region σ) ⟨(i+1,y),hy⟩ =
      (grouped (Recovery.Layer.Band.Tree.iterate (fun _ => H) D i).output m).read σ y := by
  cases h with
  | parent _ hd hc =>
    rw [daughterLaw]
    apply congrArg Law.array
    exact funext fun d => by rw [hd d]; exact (hc d).output σ

omit [Nonempty B] [Nonempty U] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem original_placed {H : Word B m → Law B}
    (h : Placed r H D z.val.1 z.val.2) :
    ∀ j, z.val.1 = j+1 → r.rule j z.val.2 = H := by
  rcases z with ⟨⟨_|i,y⟩,hy⟩
  · exact fun _ he => (Nat.succ_ne_zero _ he.symm).elim
  intro j he
  cases Nat.succ.inj he
  cases h with
  | parent h _ _ => exact h

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
