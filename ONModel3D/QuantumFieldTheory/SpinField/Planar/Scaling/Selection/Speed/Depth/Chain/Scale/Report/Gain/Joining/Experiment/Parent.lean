module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Cells
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sensor

/-! Identify the projected history with the parent record in the deeper
board. The singleton initial cell has a one-point regrouping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Growth.Private (Volume)
open Joining.Shield.Frontier (Ordered)
open scoped Classical Topology

variable {B U : Type} [Fintype B] [Fintype U] {m i N : ℕ}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Layout m}

open StatisticalMechanics NonGaussian

open Joining.Shield.Frontier.Letter.Physical (feed_succ)
open Joining.Shield.Layer.Sensor (parent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (origin single)

namespace Extends

variable {R : Layout m} {k : ℕ} (h : Extends L R k)
    (r : Rows L B) (t : Balance.Track B ρ J b G) (p : Prices L B)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

theorem initial_parent (x : R.State B U) {z : Site} (hz : z ∈ L.leaf) :
    Prod.map single id (((r.volume t p hν).frame J).cell z (h.project b x)) =
      parent b (h.embed ⟨(0,z),(L.base z).mpr hz⟩) x := by
  have ht : Recovery.Layer.Band.Tree.child 0 z (origin 0) = z := by simp [Recovery.Layer.Band.Tree.child,width,origin]
  refine Prod.ext ?_ ?_
  · change L.input (h.project b x) (Recovery.Layer.Band.Tree.child 0 z (origin 0)) = _
    rw [ht,h.input x hz]
    exact (feed_succ _ (h.node 0 _ ((L.base z).mpr hz))).symm
  exact L.atom_eq _ ((L.base z).mpr hz)

theorem next_parent (x : R.State B U) {z : Site}
    (hz : (i+1,z) ∈ L.nodes) (hc : ∀ d, L.down i z d = Recovery.Layer.Band.Tree.child m z d) :
    (Growth.Private.frame t i (r.volume t p hν).experiment (r.record t p hν)).cell z
      (h.project b x) = parent b (h.embed ⟨(i+1,z),hz⟩) x := by
  refine Prod.ext ?_ (L.atom_eq _ hz)
  refine Eq.trans ?_ ((h.word (b := b) x hz).trans
    (feed_succ x (h.node (i+1) _ hz)).symm)
  exact funext fun d => congrArg (b ∘ L.atom i (h.project b x)) (hc d).symm

end Extends

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
