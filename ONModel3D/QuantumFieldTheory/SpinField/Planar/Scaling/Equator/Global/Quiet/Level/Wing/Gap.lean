module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.End
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Inside the chamber disk every point between the old and new
support lies behind the outward tangent. Its chord distance from
the fixed end is at most three times its tangential depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Metric Real Biarc
open Pivot (center)
open scoped RealInnerProductSpace

variable {f k : Frame} {a b w e x : ℝ} {y : Space} {z : ℂ}

def between (k : Frame) (a b : ℝ) (y : Space) := k.score a y ≤ 0 ∧ 0 < k.score b y

def length (x : ℝ) := -x/10^8
def start (w : ℝ) := w/10^6-w

theorem band_normal (ha : |a| ≤ 11) (hb : |b| ≤ 11) (hy : ‖y‖ = 1)
    (h : between k a b y) : |⟪k.normal,y⟫| ≤ 6*‖y-k.base‖^2 := by
  obtain ⟨hi,hj⟩ := h
  rw [k.score_chord a hy] at hi
  rw [k.score_chord b hy] at hj
  exact abs_le.mpr (by constructor <;> linarith only [hi,hj,
    mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg ‖y-k.base‖),
    mul_le_mul_of_nonneg_right (abs_le.mp hb).2 (sq_nonneg ‖y-k.base‖),
    (sq_nonneg ‖y-k.base‖)])

theorem band_chord (ha : |a| ≤ 11) (hb : |b| ≤ 11) (hy : ‖y‖ = 1)
    (hd : ‖y-k.base‖ ≤ 1/100) (h : between k a b y) :
    ‖y-k.base‖ ≤ 3*|coord k y| := by
  have hi := Pivot.tangent_chord k hy (hd.trans (by norm_num))
  unfold coord
  linarith only [hi,band_normal ha hb hy h,mul_le_mul_of_nonneg_right hd (norm_nonneg (y-k.base)),
    norm_nonneg (y-k.base)]

theorem band_center (ha : |a| ≤ 11) (hb : |b| ≤ 11) (hy : ‖y‖ = 1)
    (h : between k a b y) :
    ‖y-Pivot.center k x‖ ≤ |coord k y-x| + 7*‖y-k.base‖^2 := by
  have hh := k.coordinates (y-Pivot.center k x)
  rw [inner_sub_right,inner_sub_right,inner_sub_right,Pivot.center_tangent,real_inner_self_eq_norm_sq] at hh
  simp only [Pivot.center,inner_add_right,real_inner_smul_right,k.bb,k.bt,k.nb,k.nt,
    mul_zero,add_zero,sub_zero] at hh
  have hi := pow_le_pow_left₀ (abs_nonneg _) (band_normal ha hb hy h) 2
  rw [sq_abs] at hi
  have he : ⟪k.base,y⟫-1 = -(‖y-k.base‖^2/2) := by
    linarith only [chord k.norm_base hy]
  rw [he] at hh
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),Pivot.center,← hh,coord,add_sq,sq_abs]
  linarith only [hi,mul_nonneg (abs_nonneg (⟪k.tangent,y⟫-x)) (sq_nonneg ‖y-k.base‖),
    sq_nonneg (‖y-k.base‖^2)]

namespace End

variable (h : End f k a w e)
include h

theorem near (hy : ‖y-f.base‖ ≤ w) : ‖y-k.base‖ ≤ 2*w := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ f.base _).trans ?_
  rw [norm_sub_rev f.base,h.distance]
  linarith only [hy]

theorem sign_inside (hb : |b| ≤ 11) (hy : ‖y‖ = 1)
    (hd : ‖y-f.base‖ < w) (hg : between k a b y) : coord k y < 0 := by
  have hp := h.radius.1
  have hu := band_chord (h.bend.trans (by norm_num)) hb hy
    ((h.near hd.le).trans (by linarith only [h.radius.2])) hg
  have he : y-f.base = (y-k.base)+(k.base-f.base) := by abel
  have hi := pow_lt_pow_left₀ hd (norm_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  rw [he,norm_add_sq_real,h.distance,real_inner_comm] at hi
  have hh := abs_real_inner_le_norm (k.base-f.base-w • k.tangent) (y-k.base)
  have hk : ⟪k.tangent,y-k.base⟫ = ⟪k.tangent,y⟫ := by rw [inner_sub_right,k.tb,sub_zero]
  rw [inner_sub_left,real_inner_smul_left,hk] at hh
  have ht := (abs_le.mp (hh.trans
    (mul_le_mul_of_nonneg_right h.chord_error (norm_nonneg _)))).1
  by_contra! hn
  rw [abs_of_nonneg hn] at hu
  unfold coord at hu
  linarith only [ht,hi,sq_nonneg ‖y-k.base‖,
    mul_le_mul_of_nonneg_left hu hp.le,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.radius.2 hp.le)
      (norm_nonneg (y-k.base)),mul_nonneg hp.le (norm_nonneg (y-k.base))]

theorem window_inside (hx : x ∈ Ico (-w) 0) :
    Pivot.Tent.window k x (length x) ⊆ f.disk w := by
  intro z hz
  have hd : ‖stereo z-Pivot.center k x‖ < 2*(-x/10^8) := hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Pivot.center k x) _).trans_lt ?_
  linarith only [hd,h.interpolate ⟨hx.1,hx.2.le⟩,hx.2,
    mul_le_mul_of_nonneg_left h.radius.2 (neg_nonneg.mpr hx.2.le)]

theorem exposure (hx : x ∈ Ico (start w) 0)
    (hz : z ∈ Pivot.Tent.window k x (length x)) :
    w/10^7 < e*coord f (stereo z) := by
  have hp := h.radius.1
  have h₀ := hx.1
  unfold start at h₀
  have hh := h.project (y := stereo z)
    (le_of_lt (h.window_inside ⟨by linarith only [h₀,hp],hx.2⟩ hz))
  have hi := (Pivot.Tent.near_coordinate k (stereo z) x).trans_lt
    (show ‖stereo z-Pivot.center k x‖ < 2*(-x/10^8) from hz)
  change |coord k (stereo z)-x| < _ at hi
  linarith only [h₀,(abs_le.mp hh).2,(abs_lt.mp hi).1,
    mul_le_mul_of_nonneg_right h.radius.2 hp.le,hp]

end End

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
