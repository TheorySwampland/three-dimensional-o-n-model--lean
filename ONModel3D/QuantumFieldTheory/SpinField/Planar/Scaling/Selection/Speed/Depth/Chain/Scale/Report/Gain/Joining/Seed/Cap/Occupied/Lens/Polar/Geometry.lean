module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Equator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Folded.Protect
import Mathlib.Tactic.Linarith

/-! In the two native charts the reflected word uses exactly its original
coordinates. Each center pays for its own distance from the equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch (Separated)
open Spherical.Projection.Registration.Patch.Cut (OpenAt)

variable {κ : Type} {F : Frame κ} {M : Model F} {w : Flow.Family}

def side (a : Bool) (w : Flow.Family) := Graph.single (pole a) (pole_norm a) w

structure Inside (M : Model F) (w : Flow.Family) : Prop where
  legal : Legal (2*M.guard) F.ratio.val w.2
  tuned : F.Tuned w
  clear : ∀ i, QFTInfra.Foundation.radius (w.2 i).center +
    6*M.guard*(w.2 i).last F.ratio.val < 2

namespace Inside

variable (h : Inside M w)
include h

theorem small (i : Fin w.1) : QFTInfra.Foundation.radius (w.2 i).center < 2 := by
  have hl := mul_pos (zero_lt_one.trans_le M.guard_pos) ((w.2 i).last_pos F.ratio_ge)
  linarith only [h.clear i,hl]

theorem full (a : Bool) : Folded.Full M (side a w) := by
  refine Folded.full_single (pole_norm a) le_rfl h.legal h.tuned (fun i => (h.small i).le) ?_
  intro i
  linarith only [h.clear i,Mobius.radius_nonneg (w.2 i).center]

theorem latitude (a : Bool) (i : Fin w.1) :
    M.guard * (side a w).finalScale F.ratio.val i <
      (if a then (side a w).point i 3 else -(side a w).point i 3) := by
  let d := (2-QFTInfra.Foundation.radius (w.2 i).center)/3
  have hd : 0 < d := div_pos (sub_pos.mpr (h.small i)) zero_lt_three
  refine lt_of_le_of_lt (Folded.last_le (zero_le_one.trans M.guard_pos) F.ratio_ge (w.2 i)) ?_
  change _ < (if a then Atlas.chart (pole a) (w.2 i).center 3
    else -Atlas.chart (pole a) (w.2 i).center 3)
  rw [Lens.height]
  refine lt_of_lt_of_le ?_ (Lens.latitude hd ?_) <;> unfold d <;> linarith only [h.clear i]

theorem clear_equator (a : Bool) : OpenAt M equator (side a w) := by
  intro i
  have ht := h.latitude a i
  have hs := mul_pos (zero_lt_one.trans_le M.guard_pos) ((side a w).final_pos F.ratio_ge i)
  refine le_trans ?_ (Atlas.component_dist _ _ 3)
  rw [show (-equator) 3 = 0 by change -(0:ℝ) = 0; exact neg_zero,sub_zero]
  split at ht
  · refine le_trans ?_ (le_abs_self _)
    linarith only [ht,hs]
  refine le_trans ?_ (neg_le_abs _)
  linarith only [ht,hs]

theorem opposite : Separated M (side true w) (side false w) := by
  intro i j
  have hp := h.latitude true i
  have hn := h.latitude false j
  rw [ite_eq_left (by decide)] at hp
  rw [ite_eq_right (by decide)] at hn
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Atlas.component_dist _ _ 3))
  linarith only [hp,hn]

end Inside
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Polar
end
