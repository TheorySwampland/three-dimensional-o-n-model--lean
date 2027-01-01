module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Carrier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Sound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Refinement and deletion preserve the localization of all original items. The mark chosen for opening inherits the carrier of its chain. -/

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

def Kept (F : Frame κ) (b r : ℝ) (x : Site) (s : Flow.Sphere) : Prop :=
  ‖s.1-r • embed x‖ + F.protect*s.2.val < b

theorem Kept.narrow (h : Kept F b r x s) (hf : Fit F) (hb : b ≤ 1) :
    8*s.2.val ≤ 2 := by
  have ht := mul_le_mul_of_nonneg_right hf.protect s.2.property.le
  unfold Kept at h
  linarith only [ht,h,hb,norm_nonneg (s.1-r • embed x)]

theorem Kept.margin (h : Kept F b r x s) (hf : Fit F) :
    ‖s.1-r • embed x‖ + 5*s.2.val < b := by
  have ht := mul_le_mul_of_nonneg_right (show 5 ≤ F.protect by linarith only [hf.protect])
    s.2.property.le
  exact (add_le_add le_rfl ht).trans_lt h

theorem kept (hc : Room.Cut F.protect F.ratio.val w s n a) (hw : Carrier F b r X w) :
    ∃ x ∈ X, Kept F b r x s := by
  obtain ⟨x,hx,he⟩ := hw.2.2 a
  obtain ⟨h₁,_,h₂,_⟩ := hc.mark.bounds hc.ratio
  rw [h₁] at he
  exact ⟨x,hx,(add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hc.ratio.pos.le)).trans_lt he⟩

theorem of_below (hf : Fit F) (hw : Carrier F b r X w) (hv : Proper F v)
    (hd : Below F.ratio.val v w) : Carrier F b r X v := by
  refine ⟨hv.legal,hv.tuned,fun i => ?_⟩
  obtain ⟨j,hj⟩ := hd i
  obtain ⟨x,hx,he⟩ := hw.2.2 j
  refine ⟨x,hx,?_⟩
  rw [hj.center]
  exact (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hj.last (of_fit hf).pos.le)).trans_lt he

theorem drop (hc : Room.Cut F.protect F.ratio.val w s n a) (hf : Fit F)
    (hw : Carrier F b r X w) :
    Carrier F b r X (unmark F.ratio.val F.ratio.property s w) :=
  of_below hf hw (hc.proper_drop hw.2.1) hc.before

theorem refine_points (hf : Fit F) (hw : Carrier F b r X w) (q : Flow.Sphere) (m : ℕ) :
    Carrier F b r X (each (Flow.yield F.protect (F.finer m)) q w) := by
  have ht : (F.finer m).val ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le)
  have ha := (of_fit hf).pos.le
  refine ⟨fun i j hij => yield_free ha ht q (hw.1 hij),tuned_yield hw.2.1 q m,fun i => ?_⟩
  obtain ⟨x,hx,he⟩ := hw.2.2 i
  refine ⟨x,hx,?_⟩
  change ‖(Flow.yield F.protect (F.finer m) q (w.2 i)).center-r • embed x‖ +
    F.protect*(Flow.yield F.protect (F.finer m) q (w.2 i)).last F.ratio.val < b
  rw [yield_center]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (yield_last ht _ _ _ _) ha)).trans_lt he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage
end
