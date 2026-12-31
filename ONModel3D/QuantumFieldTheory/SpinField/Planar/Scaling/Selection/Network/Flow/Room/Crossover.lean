module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Divide
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! For a point on either side of the cut, carry its auxiliary sphere to that side. The inner and outer scales of separation differ by a factor of sixteen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

theorem Inside.bounds (h : Ratio A B) (ha : 16 ≤ A) {a : Item} (hi : Inside A B s a) :
    radius (a.center-s.1) ≤ s.2.val/16 ∧ a.last B ≤ s.2.val := by
  have hc := hi.small h
  unfold Inside at hi
  have hd : s.2.val/A ≤ s.2.val/16 := div_le_div_of_nonneg_left
    s.2.property.le (by norm_num) ha
  have ht := mul_pos h.pos (a.last_pos h.large.le)
  exact ⟨by linarith only [hi,hd,ht],by linarith only [hc,radial_pos a.center s.1]⟩

theorem Outside.far (h : Ratio A B) (ha : 16 ≤ A) {a : Item} (ho : Outside A B s a)
    (hf : a.first ≤ 4*s.2.val) : 16*s.2.val ≤ radius (a.center-s.1) := by
  have ht := mul_le_mul_of_nonneg_right ha s.2.property.le
  have hp := mul_pos h.pos (a.last_pos h.large.le)
  rcases ho with ho|ho
  · linarith only [ho,ht,hp]
  have hr : 0 < s.2.val := s.2.property
  linarith only [ho,ht,hf,hr,radial_pos a.center s.1,a.hole_le h.one]

namespace Cut

variable {a : Fin w.1} (h : Cut A B w s k a)

include h

theorem left_below : Below B (innerPart B s w) w :=
  (Below.left _ _ _).trans h.before

theorem right_below : Below B (outerPart B h.ratio.base s w) w :=
  (Below.right _ _ _).trans h.before

theorem divide (ha : 16 ≤ A) :
    Divide B s (s.2.val/4) (innerPart B s w) (outerPart B h.ratio.base s w) w := by
  have hr : 0 < s.2.val := s.2.property
  obtain ⟨hc,hf,hl,_⟩ := h.mark.bounds h.ratio
  refine ⟨le_rfl,by linarith only [hr],⟨a,hc,hf,hl⟩,fun i => ?_,
    fun i => ((h.inside i).bounds h.ratio ha).2,fun i hi => ?_,
    h.left_below,h.right_below,h.sizes.2,h.sizes.1,h.count⟩
  · exact ((h.inside i).bounds h.ratio ha).1.trans_eq (by ring)
  exact le_trans (by linarith only [hr] : 4*(s.2.val/4) ≤ 16*s.2.val)
    ((h.outside i).far h.ratio ha (hi.trans (by linarith only [hr])))

theorem divide_left (ha : 16 ≤ A) (hi : radius (q.1-s.1) < s.2.val)
    (hg : q.2.val ≤ s.2.val) :
    Divide B s (4*s.2.val) (pad (innerPart B s w) q) (outerPart B h.ratio.base s w) (pad w q) := by
  have hr : 0 < s.2.val := s.2.property
  obtain ⟨hc,hf,hl,_⟩ := h.mark.bounds h.ratio
  obtain ⟨b,hb⟩ := old_pad w q B a
  have hact : ∃ i, ((pad w q).2 i).center = s.1 ∧ ((pad w q).2 i).first ≤ s.2.val ∧
      s.2.val ≤ ((pad w q).2 i).last B :=
    ⟨b,hb.center.symm.trans hc,hb.first.trans hf,hl.trans hb.last⟩
  refine ⟨by linarith only [hr],le_rfl,hact,fun i => ?_,fun i => ?_,
    fun i hh => ?_,h.left_below.pad q,h.right_below.trans (old_pad _ _ _),?_,?_,?_⟩
  · cases i using Fin.addCases with
    | left i =>
      simp only [pad,join,Fin.append_left]
      linarith only [((h.inside i).bounds h.ratio ha).1,hr]
    | right i =>
      simp only [pad,join,Fin.append_right]
      exact hi.le.trans_eq (by ring)
  · cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using ((h.inside i).bounds h.ratio ha).2
    | right i => simp only [pad,join,Fin.append_right]; exact hg
  · exact le_trans (le_of_eq (by ring) : 4*(4*s.2.val) ≤ 16*s.2.val)
      ((h.outside i).far h.ratio ha hh)
  · rw [pad_size,pad_size]
    have := h.sizes; omega
  · rw [pad_size,pad_size]
    have := h.sizes; omega
  rw [count_pad,count_pad]
  exact h.count

theorem divide_right (ha : 16 ≤ A) (ho : s.2.val ≤ radius (q.1-s.1)) :
    Divide B s (s.2.val/4) (innerPart B s w) (pad (outerPart B h.ratio.base s w) q) (pad w q) := by
  have d := h.divide ha
  obtain ⟨a,hc,hf,hl⟩ := d.selected
  obtain ⟨b,hb⟩ := old_pad w q B a
  refine ⟨d.low,d.high,⟨b,hb.center.symm.trans hc,hb.first.trans hf,hl.trans hb.last⟩,
    d.inner,d.last,fun i => ?_,d.small.trans (old_pad w q B),d.large.pad q,?_,?_,?_⟩
  · cases i using Fin.addCases with
    | left i => simpa only [pad,join,Fin.append_left] using d.outer i
    | right i =>
      simp only [pad,join,Fin.append_right]
      intro _
      exact le_trans (le_of_eq (by ring)) ho
  · rw [pad_size,pad_size]
    have := h.sizes; omega
  · rw [pad_size,pad_size]
    have := h.sizes; omega
  rw [count_pad,count_pad]
  exact h.count

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
