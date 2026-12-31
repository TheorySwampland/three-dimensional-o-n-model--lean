module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Tent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the affine chord coordinates to the spherical viewing
conditions. The two pivots see the same observation on the forward
side and the fixed portions at the ends of both arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Real Set Metric Biarc
open scoped RealInnerProductSpace

namespace Tent

variable {f k : Frame} {α β x L a b r e : ℝ} {z : Space} {Y : Set Space}

structure View (f : Frame) (α β x L : ℝ) (Y : Set Space) : Prop where
  near : ∀ y ∈ Y, ‖y-center f x‖ ≤ L/10000
  floor : ∀ y ∈ Y, |f.score β y| ≤ width L
  roof : ∀ y ∈ Y, |f.score α y| ≤ width L

theorem near_coordinate (f : Frame) (z : Space) (x : ℝ) :
    |⟪f.tangent,z⟫-x| ≤ ‖z-center f x‖ := by
  have hh := abs_real_inner_le_norm f.tangent (z-center f x)
  rwa [f.norm_tangent,one_mul,inner_sub_right,center_tangent] at hh

theorem shifted_distance (f : Frame) (x y : ℝ) (z : Space) :
    ‖z-center f x‖ ≤ ‖z-center f y‖+|x-y| := by
  simpa only [center_dist,abs_sub_comm y x] using
    norm_sub_le_norm_sub_add_norm_sub z (center f y) (center f x)

theorem near_pivot (h : Choice f k a b (x-e*(L/32)) L e)
    (hz : ‖z-center f x‖ ≤ L/10000) :
    ‖z-k.base‖ < L/29 ∧ L/36 ≤ ⟪k.tangent,z⟫ := by
  have hb := h.near
  rw [norm_sub_rev] at hb
  have hd : ‖z-k.base‖ < L/29 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (center f (x-e*(L/32))) _).trans_lt ?_
    have hi := shifted_distance f (x-e*(L/32)) x z
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,h.sign,
      abs_of_pos (div_pos h.length.1 (by norm_num : (0:ℝ) < 32))] at hi
    linarith only [hi,hb,hz,h.length.1]
  have he : e^2 = 1 := by rw [← sq_abs,h.sign,one_pow]
  have ht := (near_coordinate f z x).trans hz
  have hu : |e*(⟪f.tangent,z⟫-x)| ≤ L/10000 := by rw [abs_mul,h.sign,one_mul]; exact ht
  have hv := (abs_le.mp (h.project z)).1
  refine ⟨hd,?_⟩
  have hl : ‖z-k.base‖ ≤ 1/10^20 := by linarith only [hd,h.length.2]
  linarith only [hv,(abs_le.mp hu).1,show e^2*L = L by rw [he,one_mul],
    mul_le_mul_of_nonneg_left hl h.length.1.le,h.length.1]

theorem viewing (hk : Choice f k a b (x-e*(L/32)) L e)
    (hr : L ≤ r) (hy : View f α β x L Y) :
    Sight k (patch f α β x L).floor (patch f α β x L).roof Y r (turn L) (chip L) (width L) := by
  have hp := hk.length.1
  refine ⟨by unfold width; positivity,?_,by unfold turn; positivity,?_,?_,?_,?_,hy.floor,hy.roof⟩
  · unfold width
    linarith only [hr,mul_le_mul_of_nonneg_right hk.length.2 hp.le,hp]
  · intro y hz
    linarith only [(near_pivot hk (hy.near y hz)).1,hr,hp]
  · intro y hz
    have hh := (le_abs_self _).trans (abs_real_inner_le_norm k.tangent (y-k.base))
    rw [inner_sub_right,k.tb,sub_zero,k.norm_tangent,one_mul] at hh
    unfold chip
    linarith only [hh,(near_pivot hk (hy.near y hz)).2,hp]
  · intro y hz
    obtain ⟨hd,ht⟩ := near_pivot hk (hy.near y hz)
    linarith only [hd,ht,hp]
  intro y hz
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm k.tangent (y-k.base))
  rw [inner_sub_right,k.tb,sub_zero,k.norm_tangent,one_mul] at hh
  unfold width turn
  linarith only [mul_le_mul_of_nonneg_left
    ((near_pivot hk (hy.near y hz)).2.trans hh) hp.le,sq_nonneg L]

namespace Data

variable (h : Data f α β x L)
include h

theorem anchor {y : ℝ} (hk : Choice f k a b y L e) : -(3/4:ℝ) ≤ k.base 0 := by
  have hi := (component (k.base-north) 0).trans
    (norm_sub_le_norm_sub_add_norm_sub k.base f.base north)
  change |k.base 0-1| ≤ _ at hi
  linarith only [(abs_le.mp hi).1,hk.base,h.pole,h.length.2]

theorem first (hk : Choice f k α β (x-1*(L/32)) L 1) (hy : View f α β x L Y) :
    Station (patch f α β x L) k Y L (turn L) (chip L) (width L) α := by
  have hp := h.length.1
  refine ⟨h.anchor hk,by linarith only [h.length.2],h.first_visible hk,viewing hk le_rfl hy,
    ⟨by unfold chip; positivity,by unfold chip; linarith only [hp]⟩,h.roof,h.curved,?_,?_⟩
  · intro y hu hd
    rw [hk.same]
    unfold chip at hd
    have hi := (abs_real_inner_le_norm f.tangent (y-k.base))
    rw [inner_sub_right,f.norm_tangent,one_mul] at hi
    refine h.on_patch hu ((norm_sub_le_norm_sub_add_norm_sub _ k.base _).trans ?_) ?_
    · have hu := shifted_distance f 0 (x-1*(L/32)) k.base
      simp only [center,zero_smul,add_zero] at hu
      have hx := abs_add_le (-x) (L/32)
      rw [abs_neg,abs_of_pos (div_pos hp (by norm_num : (0:ℝ) < 32))] at hx
      have hb := hk.near
      unfold center at hb
      rw [show (0:ℝ)-(x-1*(L/32)) = -x+L/32 by ring] at hu
      linarith only [hu,hb,hx,h.start,hd,hp]
    constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,
      (abs_le.mp hk.coordinate).1,(abs_le.mp hk.coordinate).2,hd,hp]
  intro y hu hd ht
  have hi := (abs_le.mp (hk.project y)).2
  refine h.off hu (.inr ?_)
  have hl : ‖y-k.base‖ ≤ 1/10^20 := by linarith only [hd,h.length.2]
  linarith only [hi,ht,mul_le_mul_of_nonneg_left hl hp.le,hp]

theorem last (hk : Choice f k β α (x-(-1)*(L/32)) L (-1)) (hy : View f α β x L Y) :
    Station (patch f α β x L) k Y (4*outer) (turn L) (chip L) (width L) β := by
  have hp := h.length.1
  have hs : L ≤ 4*outer := by unfold outer; linarith only [h.length.2]
  refine ⟨h.anchor hk,by norm_num [outer],h.last_visible hk,viewing hk hs hy,
    ⟨by unfold chip; positivity,by unfold chip; linarith only [hp,hs]⟩,h.floor,h.curved',?_,?_⟩
  · intro y hu hd
    rw [hk.same]
    unfold chip at hd
    have hi := abs_real_inner_le_norm f.tangent (y-k.base)
    rw [inner_sub_right,f.norm_tangent,one_mul] at hi
    exact h.off hu (.inr (by linarith only [(abs_le.mp hi).1,
      (abs_le.mp hk.coordinate).1,hd,hp]))
  intro y hu hd ht
  have hi := (abs_le.mp (hk.project y)).2
  refine h.off hu (.inl ?_)
  unfold outer at ht hd
  have hl : ‖y-k.base‖ ≤ 1/10^20 := by linarith only [hd]
  linarith only [hi,ht,mul_le_mul_of_nonneg_left hl hp.le,hp,h.length.2]

end Data
end Tent

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
