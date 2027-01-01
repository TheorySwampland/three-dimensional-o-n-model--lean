module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Carrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One site registers the entire inner component and both cap templates. The outer component keeps all its original site assignments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage

open Network Network.Flow Network.Flow.Room
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Current.Multiple (norm_le_radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Carrier)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w u v : Flow.Family}
    {s q : Flow.Sphere} {a : Fin w.1} {x : Site} {X : Finset Site}
    {b r d D K : ℝ} {n k : ℕ} {i j : Item}

theorem center_shift (x : Site) (r : ℝ) (q s : Flow.Sphere) :
    ‖q.1-r • embed x‖ ≤ radius (q.1-s.1) + ‖s.1-r • embed x‖ :=
  (norm_sub_le_norm_sub_add_norm_sub _ s.1 _).trans
    (add_le_add (norm_le_radius _) le_rfl)

theorem Kept.inside (h : Kept F b r x s) (hf : Fit F)
    (hi : radius (q.1-s.1) < s.2.val) (hg : 8*q.2.val ≤ s.2.val) :
    Kept F b r x q := by
  have hp := mul_le_mul_of_nonneg_left hg (of_fit hf).pos.le
  have hq := mul_le_mul_of_nonneg_right hf.protect s.2.property.le
  unfold Kept at *
  have hs : 0 < s.2.val := s.2.property
  linarith only [center_shift x r q s,hp,hq,h,hi,hs]

theorem Kept.near (h : Kept F b r x s) (hf : Fit F)
    (hi : radius (i.center-s.1) + F.protect*i.last F.ratio.val < 5*s.2.val) :
    ‖i.center-r • embed x‖ + F.protect*i.last F.ratio.val < b := by
  have hd : ‖i.center-r • embed x‖ ≤ radius (i.center-s.1) + ‖s.1-r • embed x‖ :=
    center_shift x r (i.center,i.scaleOf) s
  linarith only [hd,h.margin hf,hi]

variable (hc : Room.Cut F.protect F.ratio.val w s n a) (hf : Fit F)
    (hp : Slot.Placement F (1/3)) (hw : Carrier F b r X w) (hj : Kept F b r x s)

include hc hf hp hw hj

theorem inner (i : Fin F.ends.count) :
    Carrier F b r {x} (join (innerPart F.ratio.val s w) ((F.ends.outer i).at F.ends.unit s)) := by
  have hl := hc.proper_left hw.2.1 hf hp i
  refine ⟨hl.legal,hl.tuned,fun j => ⟨x,Finset.mem_singleton_self x,hj.near hf ?_⟩⟩
  cases j using Fin.addCases with
  | left j =>
    simp only [join,Fin.append_left]
    exact lt_trans (hc.inside j) ((div_le_self s.2.property.le hf.one).trans_lt
      (lt_mul_of_one_lt_left s.2.property (by norm_num)))
  | right j =>
    simp only [join,Fin.append_right]
    exact (upper_template hf s i j).2

theorem outer (hx : x ∈ X) (i : Fin F.ends.count) :
    Carrier F b r X (join (outerPart F.ratio.val F.ratio.property s w)
      ((F.ends.inner i).at F.ends.unit s)) := by
  have hl := hc.proper_right hw.2.1 hf hp i
  refine ⟨hl.legal,hl.tuned,fun j => ?_⟩
  cases j using Fin.addCases with
  | left j =>
    simp only [join,Fin.append_left]
    exact (of_below hf hw ⟨hc.outer_legal,hc.tuned_outer hw.2.1⟩ hc.right_below).2.2 j
  | right j =>
    simp only [join,Fin.append_right]
    exact ⟨x,hx,hj.near hf ((lower_template hf s i j).trans
      (mul_lt_mul_of_pos_right (by norm_num) s.2.property))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
