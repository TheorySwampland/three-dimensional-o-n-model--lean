module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Station
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the chip the graph is one fixed hemisphere. At the
forward end each chart sees only the original equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Biarc Pivot
open scoped RealInnerProductSpace

variable {f : Frame} {l r p w m t x u e : ℝ} {y : Space}

theorem face_base (h : Guide f x u e) :
    (y ∈ (Support.based f 0).lower ↔ y 2 < u*y 1) ∧
      (y ∈ (Support.based f 0).reverse.lower ↔ u*y 1 < y 2) := by
  have hh : (Support.based f 0).score y = -(f.normal 2*(y 2-u*y 1)) := by
    change 0-⟪f.normal+(0:ℝ) • f.base,y⟫ = _
    rw [zero_smul,add_zero,h.normal,zero_sub]
  have hu : 0 < f.normal 2 := by linarith only [h.up]
  rw [Support.mem_reverse]
  change (0 < (Support.based f 0).score y ↔ _) ∧ _
  rw [hh,neg_pos,neg_neg_iff_pos,mul_pos_iff_of_pos_left hu,sub_pos]
  constructor
  · constructor <;> intro h' <;> nlinarith only [h',hu]
  exact Iff.rfl

theorem off (hh : 0 < m) (h : run l y ≤ 0 ∨ 0 ≤ run r y) :
    (patch l r w m).agrees (patch l r w m).floor y := by
  have ht : m*run l y ≤ 0 ∨ -m*run r y ≤ 0 :=
    h.imp (mul_nonpos_of_nonneg_of_nonpos hh.le) (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hh.le))
  rw [Patch.agrees,mem_below,mem_above,Support.mem_reverse]
  change (_ ↔ 0 < (patch l r w m).floor.score y) ∧ _
  rw [floor,neg_pos,neg_neg_iff_pos]
  constructor
  · exact ⟨fun hz => hz.elim id fun hz' => ht.elim (hz'.2.1.trans_le) (hz'.2.2.trans_le),Or.inl⟩
  exact ⟨And.left,fun hz => ⟨hz,.inr (ht.imp (fun hh => hh.trans_lt hz) (fun hh => hh.trans_lt hz))⟩⟩

namespace Site

variable (h : Site f l r p w m t x u e)
include h

theorem start (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ < 2*p) :
    (patch (clip l r t) r w m).agrees (Support.based f 0) y := by
  have hm := h.front (hd.trans_le (by linarith only [h.depth,h.small]))
  have hh := run_bound h.guide y
  have hk : run r y = run x y-e*(100*p)*y 1 := by rw [h.place,run,run]; ring
  have hi := mul_lt_mul_of_pos_left hm h.small
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp (coord hy 1)).2 h.small.le
  obtain ⟨hf,hg⟩ := face_base (y := y) h.guide
  rw [Patch.agrees,hf,hg]
  rcases h.side with hv|hv
  · rw [hv.1] at hk
    rw [hv.2,mem_below,mem_above]
    have hr : w*y 1 < -m*run r y := by
      rw [← h.slope,neg_mul,← mul_neg,mul_assoc]
      exact mul_lt_mul_of_pos_left
        (by linarith only [hi,hj,hk,(abs_le.mp hh).2,hd,h.small]) h.rising
    have hl : w*y 1 < m*run (clip l r t) y := by
      have ht := mul_le_mul_of_nonneg_right h.stretch.1 (show 0 ≤ y 1 by linarith only [hm])
      rw [← h.slope,mul_assoc]
      apply mul_lt_mul_of_pos_left _ h.rising
      unfold run at *
      linarith only [ht,hi,hj,hk,(abs_le.mp hh).1,hd,h.small]
    have hh' := mul_pos h.width (show 0 < y 1 by linarith only [hm])
    exact ⟨⟨fun hz => hz.elim (fun hh => hh.trans hh') And.left,
      fun hz => .inr ⟨hz,hz.trans hl,hz.trans hr⟩⟩,
      ⟨fun hz => hz.2.elim id (fun h' => h'.elim (hl.trans) (hr.trans)),
        fun hz => ⟨hh'.trans hz,.inl hz⟩⟩⟩
  rw [hv.1] at hk
  have hs : 0 ≤ run r y := by linarith only [hi,hk,(abs_le.mp hh).1,hd,h.small]
  have ha := off (l := clip l r t) (r := r) (w := w)
    h.rising (.inr hs)
  rw [hv.2.1,zero_mul,ha.1,ha.2,Support.mem_reverse]
  change (0 < (patch (clip l r t) r w m).floor.score y ↔ _) ∧ _
  rw [floor,neg_pos,neg_neg_iff_pos]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Site

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
