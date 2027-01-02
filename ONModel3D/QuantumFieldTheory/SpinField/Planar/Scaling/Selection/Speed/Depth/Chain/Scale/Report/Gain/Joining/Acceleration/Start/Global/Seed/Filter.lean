module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Slice

/-! The support label is unchanged by the width relaxation. It both grades the source and selects its exact support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000


variable {I Z : Type}
    (M) (n : ℕ) (y : Activation.Label I Z)
local notation "W" => Surface.State I Z M n
local notation "σ" => 1/(n:ℝ)

local notation "P" => (fun w : Surface.State I Z M n => Finset.card (Activation.Label.seen (Prod.fst w)))

theorem load_grade (v : N Graph) {j : ℕ} (h : y.seen.card ≤ j) :
    load M n y v ∈ Activation.grade (P) j := by
  intro f hf
  rw [load,ContinuousLinearMap.comp_apply,N.eval_reindex]
  refine Eq.trans (congrArg (N.eval _ _) (show N.pre (Prod.mk y)
    (measurable_const.prodMk measurable_id) f = 0 from ?_)) (map_zero _)
  refine Table.ext fun t => ?_
  rw [N.pre_apply]
  exact hf _ h

theorem load_slice (v : N Graph) (A : Finset I) (a θ : Wide) :
    slice A (lower a θ (load M n y v)) =
      if y.seen = A then lower a θ (load M n y v) else 0 := by
  let V := M.restrict Cell.center (σ) (univ : Finset (Cell n)) v
  let f : Surface.Chart M n → W := Prod.mk y
  have hf : Measurable f := measurable_const.prodMk measurable_id
  change slice A (lower a θ (N.reindex f hf V)) =
    if y.seen = A then lower a θ (N.reindex f hf V) else 0
  apply N.ext
  intro T
  by_cases h : y.seen = A
  · rw [ite_eq_left h,slice,lower,N.eval_push,N.eval_push,N.eval_push,
      N.eval_reindex,N.eval_reindex]
    refine congrArg (N.eval _ V) (Table.ext fun t => ?_)
    simp only [N.pre_apply,N.pull_apply,f,id_eq,h,ite_true,one_mul]
  rw [ite_eq_right h,map_zero,_root_.zero_apply,slice,lower,N.eval_push,N.eval_push,N.eval_reindex]
  refine Eq.trans (congrArg (N.eval _ V) ?_) (map_zero _)
  refine Table.ext fun t => ?_
  simp only [N.pre_apply,N.pull_apply,f,id_eq,ite_eq_right h,zero_mul,mul_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
