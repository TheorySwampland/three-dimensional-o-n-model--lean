module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Slit.Port

/-! # The affine ends of the wall cuts

A vertical leg can end on either side of the discontinuity in the
roof. Each endpoint lives strictly within one affine chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit

open Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot Arm.Slot.Step.Jump

variable {s W H r q q₀ u v t d : ℝ} {x y z : ℂ} {A C T : Set ℂ}

abbrev slice (W H u v : ℝ) : Set ℂ := panel W H u \ panel W H v

theorem panel_low (hx : x ∈ panel W H u) :
    0 < x.re ∧ x.re < W ∧ -H < x.im ∧ x.im < (1/128)*x.re := by
  rcases hx with ⟨h₁,h₂,h₃,h₄⟩|⟨h,_⟩
  · exact ⟨h₁,h₂,h₃,by linarith only [h₁,h₄]⟩
  exact h

theorem panel_before (hx : x ∈ panel W H u) (hu : x.re < u) :
    x.im < -(1/128)*x.re := by
  exact (hx.resolve_right (fun hh => hu.not_ge hh.2)).2.2.2

theorem slice_bounds (hx : x ∈ slice W H u v) :
    0 < x.re ∧ x.re < W ∧ u ≤ x.re ∧ x.re < v ∧
      -(1/128)*x.re ≤ x.im ∧ x.im < (1/128)*x.re := by
  have h := panel_low hx.1
  have hl := le_of_not_gt (fun hy => hx.2 (.inl ⟨h.1,h.2.1,h.2.2.1,hy⟩))
  have ha : u ≤ x.re := le_of_not_gt fun hh => hl.not_gt (panel_before hx.1 hh)
  have hb : x.re < v := lt_of_not_ge fun hh => hx.2 (.inr ⟨h,hh⟩)
  exact ⟨h.1,h.2.1,ha,hb,hl,h.2.2.2⟩

theorem panel_disjoint (W H u v : ℝ) : Disjoint (slice W H u v) (panel W H v) :=
  disjoint_left.mpr fun _ h => h.2

theorem far_disjoint (r q W H v : ℝ) : Disjoint (far r q) (panel W H v) :=
  disjoint_left.mpr fun _ h h' => h.2.1.not_ge (panel_low h').1.le

/-- The active roof is affine on the endpoint's whole horizontal neighborhood. -/
def Roof (u v c t s : ℝ) : Prop :=
  (c+s/16 ≤ u ∧ t = -(1/128)) ∨ (v+s/16 ≤ c ∧ t = 1/128)

theorem Roof.bound {c : ℝ} (h : Roof u v c t s) : |t| ≤ 1/128 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num

theorem Roof.active {c : ℝ} (h : Roof u v c t s) (x : ℂ) (huv : u ≤ v)
    (hx : |x.re-c| < s/16) (hx₀ : 0 < x.re) (hx₁ : x.re < W) (hb : -H < x.im) :
    (x ∈ panel W H v ↔ x.im < t*x.re) ∧ x ∉ slice W H u v := by
  rcases h with ⟨hu,rfl⟩|⟨hv,rfl⟩
  · have ha : x.re < u := by linarith only [(abs_lt.mp hx).2,hu]
    exact ⟨⟨fun hm => panel_before hm (ha.trans_le huv),
      fun hy => .inl ⟨hx₀,hx₁,hb,hy⟩⟩,fun hm => ha.not_ge (slice_bounds hm).2.2.1⟩
  have ha : v ≤ x.re := by linarith only [(abs_lt.mp hx).1,hv]
  exact ⟨⟨fun hm => (panel_low hm).2.2.2,fun hy => .inr ⟨⟨hx₀,hx₁,hb,hy⟩,ha⟩⟩,
    fun hm => (slice_bounds hm).2.2.2.1.not_ge ha⟩


structure Ridge (W H u v s c t : ℝ) : Prop where
  pos : 0 < s
  height : s/15 ≤ H
  width : u ≤ v
  lower : s/8 ≤ c
  upper : c ≤ 3*s
  right : c+s/8 ≤ W
  roof : Roof u v c t s

namespace Ridge

variable {c : ℝ} (h : Ridge W H u v s c t)

include h

private theorem side (x : ℂ) (hx : |x.re-c| < s/16) (hb : -H < x.im) :
    (x ∈ panel W H v ↔ x.im < t*x.re) ∧ x ∉ slice W H u v :=
  h.roof.active x h.width hx
    (by linarith only [h.pos,h.lower,(abs_lt.mp hx).1])
    (by linarith only [h.pos,h.right,(abs_lt.mp hx).2]) hb

theorem chart (r q : ℝ) (z : ℂ)
    (hz : Close (2*ρ*s) z ⟨c,t*c⟩) :
    (z ∈ panel W H v ↔ z.im < t*z.re) ∧ z ∉ slice W H u v ∪ far r q := by
  have ha : |z.re-c| < s/16 := hz.1.trans_le (by unfold ρ; linarith only [h.pos])
  have hi : |z.im-t*c| < 2*ρ*s := hz.2
  have hh : -H < z.im := by
    have hm := mul_le_mul_of_nonneg_right (abs_le.mp h.roof.bound).1
      (by linarith only [h.lower,h.pos] : 0 ≤ c)
    unfold ρ at hi
    linarith only [hm,h.upper,h.height,(abs_lt.mp hi).1,h.pos]
  have hv := h.side z ha hh
  refine ⟨hv.1,fun hz => hz.elim hv.2 ?_⟩
  intro hf
  linarith only [hf.2.1,(abs_lt.mp ha).1,h.lower,h.pos]

theorem catch_top (hd : 0 < d) (hd' : d < s/1000000) (he : d = gap q₀ s/1000)
    (hx : x ∈ panel W H v) (hy : y ∉ panel W H v)
    (hb : -s/16-d ≤ x.im) (hc : Close d x y) (hl : |x.re-c| ≤ d) :
    ‖x-Complex.mk c (t*c)‖ < gap q₀ s := by
  have h₁ := abs_lt.mp hc.1
  have h₂ := abs_lt.mp hc.2
  have hh : |y.re-c| < 2*d :=
    (abs_sub_le y.re x.re c).trans_lt (by rw [abs_sub_comm y.re]; linarith only [hc.1,hl])
  have ht := (h.side x (by linarith only [hl,hd',h.pos]) (panel_low hx).2.2.1).1.mp hx
  have hu := not_lt.mp (fun h' => hy ((h.side y (by linarith only [hh,hd',h.pos])
    (by linarith only [h₂.2,hb,h.height,h.pos,hd'])).1.mpr h'))
  have slope (w : ℂ) (hw : |w.re-c| ≤ 2*d) : |t*w.re-t*c| ≤ 2*d := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.roof.bound.trans (by norm_num))).trans hw
  exact caught hd he (by linarith only [hl,hd])
    (abs_le.mpr ⟨by linarith only [hu,(abs_le.mp (slope y hh.le)).1,h₂.1,hd],
      by linarith only [ht,(abs_le.mp (slope x (by linarith only [hl,hd]))).2,hd]⟩)

end Ridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Slit
end
