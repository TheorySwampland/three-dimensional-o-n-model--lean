module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The advancing edge is well inside the physical rectangle.
The first pivot therefore fits in that rectangle, while the other
pivot contains the two enlarged frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Real Set Metric Biarc

def radius (a s : ℝ) := 10^9*(a+s)

variable {f k : Frame} {x u c a s p m w r : ℝ} {z : ℂ}

namespace Size

variable (h : Size c a s w p m)
include h

theorem positive : 0 < radius a s := by unfold radius; linarith only [h.span.1,h.depth.1]

theorem short : radius a s ≤ 1/10^25 := by unfold radius; linarith only [h.span.2,h.depth.2]

theorem center_bound : c ∈ Icc (1:ℝ) 3 :=
  ⟨by linarith only [h.center.1],by linarith only [h.center.2]⟩

theorem local_bound (hx : x ∈ Icc (c-a-s/2) (c+a+s/2)) : x ∈ Icc (1:ℝ) 3 :=
  ⟨by linarith only [h.endpoints.1.1,hx.1],by linarith only [h.endpoints.2.2,hx.2]⟩

theorem inside_room (hx : x ∈ Icc (c-a-s/2) (c+a+s/2))
    (hz : ‖z-(x:ℂ)‖ < s/4) : z ∈ room c a s := by
  have h₁ := (Complex.abs_re_le_norm _).trans_lt hz
  have h₂ := (Complex.abs_im_le_norm _).trans_lt hz
  rw [Complex.sub_re,Complex.ofReal_re] at h₁
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero] at h₂
  exact ⟨abs_lt.mpr ⟨by linarith only [(abs_lt.mp h₁).1,hx.1],
    by linarith only [(abs_lt.mp h₁).2,hx.2]⟩,
    by linarith only [(abs_lt.mp h₂).1,h.depth.1],by linarith only [(abs_lt.mp h₂).2,h.depth.1]⟩

theorem left_disk (hx : x ∈ Icc (c-a-s/2) (c+a+s/2)) (hg : Guide f (axisX x) w 1) :
    f.disk (Long.small p) ⊆ room c a s := by
  intro z hz
  have hh : ‖stereo z-f.base‖ < 10^5*p := hz
  have ht := hg.locate (h.local_bound hx)
  rw [abs_of_pos h.thickness,norm_sub_rev] at ht
  have hu := unproject (h.local_bound hx) (stereo_bound hg.anchor
    (show ‖stereo z-f.base‖ ≤ 1/100 by linarith only [hh,h.pitch,h.depth.2])).le
  exact h.inside_room hx (by linarith only [hh,hu,ht,h.pitch,h.narrow,h.small,
    norm_sub_le_norm_sub_add_norm_sub (stereo z) f.base (stereo (x:ℂ))])

theorem outer_room : room c a s ⊆ ball (c:ℂ) (100*radius a s) := by
  intro z hz
  have hh := Complex.norm_le_abs_re_add_abs_im (z-(c:ℂ))
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero] at hh
  rw [mem_ball,dist_eq_norm,radius]
  linarith only [hh,hz.1,(h.window hz).2.1,h.span.1,h.depth.1]

theorem disks (hr : r ∈ Ico (start c a s+10^7*p) (stop c a s))
    (hf : Front f c a s w p m r) (hk : Back k c a s w p m r) :
    f.disk (Long.small p) ⊆ room c a s ∧
      ball (c:ℂ) (200*radius a s) ⊆ k.disk (large a s) := by
  obtain ⟨x,hx,he⟩ := h.middle_point hr
  have hg := hf.guide
  rw [← he] at hg
  refine ⟨h.left_disk hx hg,?_⟩
  intro z hz
  have h₁ := (Strong.Chord.contract z (c:ℂ)).trans_lt
    (show ‖z-(c:ℂ)‖ < 200*radius a s by rw [← dist_eq_norm]; exact mem_ball.mp hz)
  have h₂ := Strong.Chord.contract (c:ℂ) (x:ℂ)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at h₂
  have h₃ := hg.locate (h.local_bound hx)
  rw [abs_of_pos h.thickness] at h₃
  have h₄ := (h.connect hf hk).offset
  rw [norm_sub_rev,Long.small] at h₄
  have hh : |c-x| ≤ a+s := abs_le.mpr ⟨by linarith only [hx.2,h.depth.1],
    by linarith only [hx.1,h.depth.1]⟩
  change ‖stereo z-k.base‖ < large a s
  unfold large
  unfold radius at h₁
  linarith only [h₁,h₂,h₃,h₄,hh,h.pitch,h.narrow,h.depth.1,h.span.1,
    norm_sub_le_norm_sub_add_norm_sub (stereo z) (stereo (c:ℂ)) k.base,
    norm_sub_le_norm_sub_add_norm_sub (stereo (c:ℂ)) (stereo (x:ℂ)) k.base,
    norm_sub_le_norm_sub_add_norm_sub (stereo (x:ℂ)) f.base k.base]

end Size
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
