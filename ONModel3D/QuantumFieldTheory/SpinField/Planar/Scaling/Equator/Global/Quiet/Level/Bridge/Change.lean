module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Hinge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! After inserting the hinge, the two exceptional sets belong
to separated slits. Their common background is the genuine
lower half-plane in the quarter-turned coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (arc)
open Pivot.Tent (score_order)
open Corner.Thin (Changes)
open UniqueCFT.Geometry.Pulse (below)
open scoped RealInnerProductSpace

variable {f : Frame} {R l a b : ℝ} {z : ℂ}

def before (f : Frame) (R a l : ℝ) := region f R a 0 a ∪ hinge f R l
def after (f : Frame) (R a b l : ℝ) := advance f R a b 0 l ∪ hinge f R l

theorem before_open (f : Frame) (R a l : ℝ) : IsOpen (before f R a l) :=
  (region_open _ _ _ _ _).union (hinge_open _ _ _)

theorem after_open (f : Frame) (R a b l : ℝ) : IsOpen (after f R a b l) :=
  (stage_open (region_open _ _ _ _ _) (region_open _ _ _ _ _) _ _ _ _).union (hinge_open _ _ _)

theorem band_of_scores (ha : |a| ≤ 11) (hb : |b| ≤ 11) (hd : ‖stereo z-f.base‖ ≤ R)
    (hs : between f a b (stereo z)) : z ∈ band f R :=
  ⟨hd,(band_normal ha hb (stereo_unit z) hs).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hd 2) (by norm_num))⟩

namespace Strip

variable (h : Strip f R l)
include h

theorem only_outside (hz : z ∈ arc f 0) (hn : z ∉ before f R a l) :
    quarterTurn z ∈ first f R l ∪ last f R l := by
  have hd : ‖stereo z-f.base‖ ≤ R := le_of_not_gt fun hi => hn (.inl (.inr ⟨hz,.inl hi⟩))
  have ht : between f (-8) 0 (stereo z) :=
    ⟨le_of_not_gt fun he => hn (.inl (.inr ⟨hz,.inr (.inl he)⟩)),hz⟩
  refine h.slit_pair (band_of_scores (by norm_num) (by norm_num) hd ht) ?_
  intro hx
  have hh := band_chord (by norm_num) (by norm_num) (stereo_unit z)
    (hd.trans (by linarith only [h.size.2])) ht
  have hi : |coord f (stereo z)| < l/2 :=
    abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp hx).1,(abs_lt.mp hx).2,h.width.1])
  exact hn (.inr ⟨show ‖stereo z-f.base‖ < R by
    linarith only [hh,hi,h.width.2,h.size.1],hz,hx⟩)

theorem first_change (ha : a ∈ Icc (-5:ℝ) (-4)) (hb : b ∈ Icc (-1:ℝ) (-(1/2)))
    (hz : z ∈ after f R a b l) (hn : z ∉ before f R a l) :
    quarterTurn z ∈ first f R l := by
  have hh : z ∉ region f R a 0 a := fun he => hn (.inl he)
  obtain ⟨hu,ht,hx⟩ := (hz.resolve_right (fun hi => hn (.inr hi))).resolve_left hh
  have hd := (region_diff hu hh).1
  have ha' : -8 ≤ a := by linarith only [ha.1]
  have hb' : a ≤ b := by linarith only [ha.2,hb.1]
  have hg : between f a b (stereo z) :=
    ⟨le_of_not_gt (fun h' => hh ((region_gate ha' le_rfl hd hx).mpr h')),
      (region_gate ha' hb' hd hx).mp hu⟩
  have hf : |a| ≤ 11 := abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2])
  have he : |b| ≤ 11 := abs_le.mpr (by constructor <;> linarith only [hb.1,hb.2])
  apply h.left_slit (band_of_scores hf he (le_of_lt hd) hg)
  change coord f (stereo z) < -l at ht
  linarith only [ht,h.width.1]

theorem last_probe (hz : z ∈ probe f R) : quarterTurn z ∈ last f R l := by
  have hh : between f (-8) 8 (stereo z) := ⟨le_of_lt hz.2.2.2,hz.2.2.1⟩
  apply h.right_slit (band_of_scores (by norm_num) (by norm_num) (le_of_lt hz.1) hh)
  linarith only [show 0 < coord f (stereo z) from hz.2.1,h.width.1]

theorem after_disjoint (hab : a ≤ b) : Disjoint (after f R a b l) (probe f R) :=
  disjoint_union_left.mpr
    ⟨(region_disjoint hab).mono_left (stage_subset (region_mono f R a 0 hab)),
      (probe_disjoint f R).symm.mono_left (fun _ hz => h.hinge_inside hz)⟩

theorem changes (hp : (a,b) ∈ sample) :
    Changes (below 0) (first f R l) (last f R l)
      (quarterTurn '' before f R a l) (quarterTurn '' after f R a b l)
      (quarterTurn '' probe f R) := by
  have ha : a ∈ Icc (-5:ℝ) (-4) := hp.1
  have hb : b ∈ Icc (-1:ℝ) (-(1/2)) := hp.2
  have hab : a ≤ b := by linarith only [ha.2,hb.1]
  have hi : before f R a l ⊆ after f R a b l := union_subset_union subset_union_left Subset.rfl
  have hd := h.after_disjoint hab
  refine ⟨quarterTurn.isOpenMap _ (before_open _ _ _ _),quarterTurn.isOpenMap _
      (after_open _ _ _ _ _),quarterTurn.isOpenMap _ (probe_open _ _),image_mono hi,
    ?_,?_,?_,?_,?_⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨z,hz,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp hd hz (quarterTurn.injective he ▸ hy)
  · intro y hy
    obtain ⟨z,rfl⟩ := quarterTurn.surjective y
    exact h.only_outside ((h.hemisphere _).mpr hy.1) (fun hz => hy.2 ⟨_,hz,rfl⟩)
  · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    exfalso
    apply hn
    apply (h.hemisphere _).mp
    rcases hz with hu|hu
    · rcases stage_subset (region_mono f R a 0 hab) hu with ⟨_,hv⟩|hv
      · rcases hv with hv|hv
        · exact lt_of_lt_of_le hv (score_order f (by norm_num : (-8:ℝ) ≤ 0) (stereo_unit z))
        exact lt_of_lt_of_le hv.2 (score_order f (by linarith only [hb.2] : b ≤ 0) (stereo_unit z))
      exact hv.1
    exact hu.2.1
  · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    exact h.first_change ha hb hz (fun hh => hn ⟨_,hh,rfl⟩)
  rintro _ ⟨z,hz,rfl⟩
  exact h.last_probe hz

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
