module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Facing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A radial slit on the first right arc separates the changed
part from the entire left probe. The common true-circle exterior
fills the slit whenever it exits the measurement disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Wing.Collar (Room radius offset shell cut)
open Strong.Opening (inset)
open Strong.Hinge (arc)

variable {f j : Frame} {R l a b d : ℝ} {z : ℂ}

theorem short_chord (ha : |a| ≤ 11) (hb : |b| ≤ 11) (hd : ‖stereo z-f.base‖ ≤ 1/100)
    (h : between f a b (stereo z)) :
    ‖stereo z-f.base‖ ≤ (3/2)*|coord f (stereo z)| := by
  have hh := band_center (x := 0) ha hb (stereo_unit z) h
  rw [Pivot.center,zero_smul,add_zero,sub_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hd (norm_nonneg (stereo z-f.base)),
    norm_nonneg (stereo z-f.base)]

namespace Facing

variable (h : Facing j f a R)
include h

theorem arc_eq (z : ℂ) : z ∈ j.cut (a,a) 0 ↔ z ∈ arc f a := by
  rw [Frame.cut,mem_preimage,Frame.panel,mem_ofPred_eq,arc,mem_ofPred_eq,h.score]
  exact ⟨fun hh => hh.elim And.left (fun h' => h'.elim And.right And.right),
    fun hh => .inl ⟨hh,hh⟩⟩

theorem probe_far (hz : z ∈ probe f R) : 2*R ≤ radius z := by
  have hi : between f (-8) 8 (stereo z) := ⟨le_of_lt hz.2.2.2,hz.2.2.1⟩
  exact h.behind (le_of_lt hz.2.1) (band_chord (by norm_num) (by norm_num)
    (stereo_unit z) ((le_of_lt hz.1).trans (by linarith only [h.size.2])) hi)

omit h in
theorem original (ha : -8 ≤ a) (hz : z ∈ region f R a a a) : z ∈ arc f a := by
  rcases hz with ⟨_,hp⟩|hp
  · exact hp.elim (fun hh => lt_of_lt_of_le hh
      (Pivot.Tent.score_order f ha (stereo_unit z))) And.right
  exact hp.1

theorem nearby (hz : z ∈ arc f a) (hd : radius z < 2*R) : z ∈ region f R a a a := by
  refine .inr ⟨hz,?_⟩
  by_cases hi : R < ‖stereo z-f.base‖
  · exact .inl hi
  right
  by_cases hh : 0 < f.score (-8) (stereo z)
  · exact .inl hh
  refine .inr ⟨?_,hz⟩
  have hg : between f (-8) a (stereo z) := ⟨le_of_not_gt hh,hz⟩
  have ht := band_chord (by norm_num) (h.order.trans (by norm_num)) (stereo_unit z)
    ((le_of_not_gt hi).trans (by linarith only [h.size.2])) hg
  exact lt_of_not_ge fun he => hd.not_ge (h.behind he ht)

theorem change_near (ha : -8 ≤ a) (hb : |b| ≤ 10)
    (hl : l ∈ Ioc (0:ℝ) (R/4)) (hz : z ∈ advance f R a b a l)
    (hn : z ∉ region f R a a a) : radius z ≤ 2*R-l/2 := by
  obtain ⟨hu,ht,hx⟩ := hz.resolve_left hn
  have hi := (region_diff hu hn).1
  have hg : between f a b (stereo z) := by
    refine ⟨le_of_not_gt fun he => hn ((region_gate ha le_rfl hi hx).mpr he),?_⟩
    have hh := (hu.resolve_right (fun hy => hn (.inr hy))).2
    exact (hh.resolve_left (fun hy => hn (.inl ⟨hi,.inl hy⟩))).2
  exact h.ahead (le_of_lt hi) ht hl (short_chord (h.order.trans (by norm_num))
    (hb.trans (by norm_num)) ((le_of_lt hi).trans (by linarith only [h.size.2])) hg)

theorem gate (w : Room (2*R) l d) (ha : -8 ≤ a) (hb : |b| ≤ 10) :
    Pivot.Gate (inset (shell j (a,a) (2*R) l) 0)
      (region f R a a a) (advance f R a b a l) (probe f R) (cut (2*R) l d) d := by
  have hl : l ∈ Ioc (0:ℝ) (R/4) :=
    ⟨w.length.1,by linarith only [w.length.2,h.size.1]⟩
  have hh {z : ℂ} (hz : z ∈ advance f R a b a l) (hn : z ∉ region f R a a a) :
      cut (2*R) l d z < -(120*d) := by
    apply w.low
    unfold offset Wing.Collar.center
    linarith only [h.change_near ha hb hl hz hn,hl.1]
  refine ⟨?_,stage_open (region_open _ _ _ _ _) (region_open _ _ _ _ _) _ _ _ _,
    probe_open _ _,region_disjoint le_rfl,?_,?_,?_⟩
  · rw [w.inside h.point h.normal]
    exact fun z hz => h.nearby ((h.arc_eq z).mp hz.2)
      (w.interval (le_of_lt hz.1)).2
  · intro z hz
    apply w.high
    unfold offset Wing.Collar.center
    linarith only [h.probe_far hz,hl.1]
  · intro z hz ht
    by_contra hn
    linarith only [hh hz hn,ht,w.pos]
  intro z hz ht
  rw [w.inside h.point h.normal]
  have hn : z ∈ region f R a a a :=
    by_contra fun he => (hh hz he).not_ge (abs_le.mp ht).1
  exact ⟨(w.middle ht).trans (by linarith only [hl.1]),(h.arc_eq z).mpr (original ha hn)⟩

end Facing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
