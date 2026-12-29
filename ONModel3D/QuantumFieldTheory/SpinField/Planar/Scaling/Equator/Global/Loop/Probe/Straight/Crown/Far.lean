module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Crown.Local

/-! The discarded pieces have clearance on the disk scale. For the outer
wing the information estimate starts on the retained side of the pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown

open UniqueCFT.Geometry.Crown UniqueCFT.Geometry.Crown.Layout
open Set

variable {g : Layout} {n : ℕ} {N b e : ℝ} {P Q : Set ℂ}

def other (g : Layout) (i : Bool) :=
  (g.keep i \ (g.band i true ∪ g.band i false)) ∪ g.wing (!i) ∪ g.joint

private theorem clearance (g : Layout) (i : Bool) :
    ∀ z ∈ g.wing i \ g.keep i, ∀ w ∈ other g i, g.d/100 ≤ dist z w := by
  intro z hz w hw
  rcases far_depth hz with ⟨hd,hy⟩|⟨rfl,hy⟩
  · rcases hw with (h|h)|h
    · linarith only [hd,outside_band h,(abs_le.mp (g.depth_dist i z w)).2,g.d_pos]
    · rcases opposite_depth (i := i) (Or.inl h) with ho|ho
      · linarith only [hd,ho,(abs_le.mp (g.depth_dist i z w)).2,g.d_pos]
      · cases i
        · linarith only [ho,hy rfl,(abs_le.mp (im_dist z w)).2,g.d_pos]
        · linarith only [ho,(inner_location h).2,g.d_pos]
    · have hh : g.depth i w ≤ 9*g.d/8 := (axis_le i _).trans (joint_location h).1.le
      linarith only [hd,hh,(abs_le.mp (g.depth_dist i z w)).2,g.d_pos]
  · have he : -(2*g.d) < w.im := by
      rcases hw with (h|h)|h
      · linarith only [(keep_location h.1).2.1,g.d_pos]
      · linarith only [(inner_location h).2,g.d_pos]
      · linarith only [(joint_location h).2.1]
    linarith only [he,hy,(abs_le.mp (im_dist z w)).1,g.d_pos]

private theorem inner_bound {z : ℂ} (hz : z ∈ g.wing false) :
    ‖z‖ ≤ 2*g.X + 2*g.d := by
  obtain ⟨j,hj⟩ := axis_choice z.re
  have ho : -g.X ≤ g.offset j z := by
    rw [offset,hj]
    linarith only [abs_nonneg z.re]
  have h₀ := mul_le_mul_of_nonneg_left ho g.sine
  have h₁ := above_neg hz.1 j
  rw [above] at h₁
  have hi : z.im ≤ g.X := by
    by_contra! ht
    have ha := mul_lt_mul_of_pos_left ht g.c_pos
    have hX := mul_le_mul_of_nonneg_right (show g.s ≤ g.c by linarith only [g.small,g.cosine]) g.X_pos.le
    linarith only [h₀,h₁,ha,hX]
  have hb := inner_location hz
  have hm : |z.im| ≤ g.X + 2*g.d := abs_le.mpr
    ⟨by linarith only [hb.2,g.X_pos,g.d_pos],by linarith only [hi,g.d_pos]⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (by linarith only [hb.1,hm])

theorem local_inner (h : g.Track n N b e) :
    Localized n (g.wing false \ g.keep false) (other g false) := by
  apply broad h _ (clearance g false)
  intro z hz
  linarith only [inner_bound hz.1,h.size,g.wide,h.positive]

theorem local_outer (h : g.Track n N b e) :
    Localized n (other g true) (g.wing true \ g.keep true) := by
  refine broad h ?_ (fun z hz w hw => (clearance g true w hw z hz).trans_eq (dist_comm w z))
  rintro z ((hk|hi)|hj)
  · obtain ⟨hx,hy,hz⟩ := keep_location hk.1
    have ht : |z.im| ≤ 2*g.d := abs_le.mpr ⟨by linarith only [hy,g.d_pos],
      by linarith only [hz,g.d_pos]⟩
    linarith only [Complex.norm_le_abs_re_add_abs_im z,ht,(abs_le.mp hx).2,h.size,g.wide,h.positive]
  · linarith only [inner_bound hi,h.size,g.wide,h.positive]
  · obtain ⟨hx,hy,hz⟩ := joint_location hj
    have ht : |z.im| ≤ 2*g.d := abs_le.mpr ⟨by linarith only [hy],
      by linarith only [hz,g.d_pos]⟩
    linarith only [Complex.norm_le_abs_re_add_abs_im z,ht,(abs_lt.mp hx).2,h.size,g.wide,h.positive]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Crown
end
