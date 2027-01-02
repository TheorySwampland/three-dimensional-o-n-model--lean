module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Spot
import Mathlib.Tactic.Linarith

/-! A gap shell leaves an unused inner ball. Its outer radius is strictly below the next test radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Precision.Circuit.Prune
open Network

variable {s L L₀ B : ℝ} {x : Point 2} {r : Spacing} {U : Set Volume.Space}

theorem gap_space (hs : 100 ≤ s)
    (hi : U ⊆ Metric.ball (Volume.center x) (r.val / 10^6))
    (ho : 10^7 * s^2 * r.val ≤ L) :
    U ⊆ Metric.ball (Volume.center x) (r.val / 2) ∧ r.val ≤ L ∧
    Disjoint ((gapRing x r).shell s) U ∧
    (gapRing x r).shell s ∪ U ⊆ Metric.ball (Volume.center x) (2*L) := by
  have he : (gapRing x r).extent s ≤ L := by
    change 10^6 * s^2 * (10*r.val) ≤ L
    linarith only [ho]
  have hm := Nest.Ring.extent_large (a := gapRing x r) (by linarith only [hs] : 1 ≤ s)
  change 10^6 * (10*r.val) ≤ _ at hm
  have hr : 0 < r.val := r.property
  have hL : r.val ≤ L := by linarith only [hr,hm,he]
  refine ⟨hi.trans (Metric.ball_subset_ball ?_),hL,Set.disjoint_left.mpr ?_,Set.union_subset ?_ ?_⟩
  · linarith only [hr]
  · intro z hz hu
    have hl : 10*r.val / 10^7 ≤ dist z (Volume.center x) := hz.1
    linarith only [hl,Metric.mem_ball.mp (hi hu)]
  · intro z hz
    exact Metric.mem_ball.mpr ((hz.2.trans he).trans_lt
      (by linarith only [hL,hr] : L < 2*L))
  exact hi.trans (Metric.ball_subset_ball (by linarith only [hL,hr]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
