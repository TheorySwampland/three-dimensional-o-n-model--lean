module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Journey
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Orient the central window so that the higher support is on the
left. The complete initial condition has the lower support on both
sides, augmented by the higher one behind the front. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Real Set Metric Biarc
open Pivot (backward backward_tangent)
open scoped RealInnerProductSpace

variable {f g k j : Frame} {p : ℝ × ℝ} {w l a b : ℝ} {z : ℂ} {N : Set ℂ}

structure Center (f g : Frame) (a b w : ℝ) (N : Set ℂ) : Prop where
  base : g.base = f.base
  normal : g.normal = f.normal
  side : ∀ y, |coord g y| = |coord f y|
  roof : |a| ≤ 10
  floor : |b| ≤ 10
  order : b < a
  test : ∀ z ∈ f.disk w, z ∈ N ↔
    0 < g.score b (stereo z) ∨ coord g (stereo z) < 0 ∧ 0 < g.score a (stereo z)

namespace Journey

variable (h : Journey f p w l)
include h

theorem panel (hz : z ∈ f.disk w) :
    z ∈ old f p w ↔ stereo z ∈ f.panel p 0 :=
  (h.old_mem hz).trans (f.panel_iff (h.launch.1.trans (by norm_num))
    (h.launch.2.1.trans (by norm_num)) (stereo_unit z)
    ((le_of_lt hz).trans (by linarith only [h.size.2]))).symm

theorem left_center (he : p.2 < p.1) :
    Center f f p.1 p.2 w (old f p w) := by
  refine ⟨rfl,rfl,fun _ => rfl,h.launch.1,h.launch.2.1,he,?_⟩
  intro z hz
  have hi := Pivot.Tent.score_order f he.le (stereo_unit z)
  rw [h.panel hz]
  constructor
  · rintro (hh|hh|hh)
    · exact .inl hh.2
    · exact .inr hh
    exact .inl hh.2
  rintro (hh|hh)
  · exact .inl ⟨hh.trans_le hi,hh⟩
  exact .inr (.inl hh)

theorem right_center (he : p.1 < p.2) :
    Center f (backward f) p.2 p.1 w (old f p w) := by
  refine ⟨rfl,rfl,?_,h.launch.2.1,h.launch.1,he,?_⟩
  · intro y
    rw [coord,coord,backward_tangent,inner_neg_left,abs_neg]
  intro z hz
  have hi := Pivot.Tent.score_order f he.le (stereo_unit z)
  rw [h.panel hz,coord,backward_tangent,inner_neg_left,neg_lt_zero]
  change _ ↔ 0 < f.score p.1 (stereo z) ∨ 0 < ⟪f.tangent,stereo z⟫ ∧ 0 < f.score p.2 (stereo z)
  constructor
  · rintro (hh|hh|hh)
    · exact .inl hh.1
    · exact .inl hh.2
    exact .inr hh
  rintro (hh|hh)
  · exact .inl ⟨hh,hh.trans_le hi⟩
  exact .inr (.inr hh)

theorem upper (hz : z ∈ fresh f p w l) : ⟪f.normal,stereo z⟫ ≤ 10*w^2 := by
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt hz.1
  have hh (a e t : ℝ) (ha : |a| ≤ 10) (he : e^2 = 1) (ht : t ≤ 1)
      (hi : 0 < f.gain a w e t (stereo z)) : ⟪f.normal,stereo z⟫ ≤ 10*w^2 := by
    rw [f.gain_eq ha h.radius he (stereo_unit z),f.score_chord a (stereo_unit z)] at hi
    have hu : ‖stereo z-f.anchor a w e‖ ≤ 2*w := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans ?_
      rw [norm_sub_rev f.base,f.anchor_distance ha h.radius he]
      linarith only [hd]
    linarith only [hi,mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg ‖stereo z-f.base‖),
      mul_le_mul_of_nonneg_right ht (sq_nonneg ‖stereo z-f.anchor a w e‖),
      pow_le_pow_left₀ (norm_nonneg _) hd 2,pow_le_pow_left₀ (norm_nonneg _) hu 2,sq_nonneg w]
  have hi : 0 < f.travel p w l (stereo z) := hz.2
  unfold Frame.travel at hi
  split at hi
  · exact hh _ _ _ h.launch.1 (by norm_num) (by linarith only [h.time.2]) hi
  exact hh _ _ _ h.launch.2.1 (by norm_num)
    (by linarith only [(clock_bounds h.launch h.radius h.duration).2,h.time.2]) hi

end Journey

namespace Center

variable (c : Center f g a b w N)
include c

theorem window (hw : 0 < w) : Pivot.Tent.window g 0 (w/3) ⊆ f.disk w := by
  intro z hz
  change ‖stereo z-Pivot.center g 0‖ < 2*(w/3) at hz
  rw [Pivot.center,zero_smul,add_zero,c.base] at hz
  exact hz.trans (by linarith only [hw])

theorem data (hf : f.base = north) (hn : f.normal = triple 0 1 0)
    (hw : w ∈ Ioc (0:ℝ) (1/10^80)) (ha : a ≠ 0) (hb : b ≠ 0) :
    Pivot.Tent.Data g a b 0 (w/3) := by
  have hp := hw.1
  refine ⟨⟨by positivity,by linarith only [hw.2]⟩,by rw [abs_zero]; positivity,
    c.roof.trans (by norm_num),c.floor.trans (by norm_num),c.order,ha,hb,?_,?_⟩
  · rw [c.base,hf,sub_self,norm_zero]
    norm_num
  rw [c.normal,hn,sub_self,norm_zero]
  norm_num

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
