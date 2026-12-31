module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Slit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Insert the missing part of the lower half-plane in a short
strip centered one third of the way across the cutoff. The strip
is narrow enough for one pivot reading at scale one hundredth
of the cutoff length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Biarc Wing
open Strong.Hinge (arc arc_open)
open Pivot.Tent (window tube near_coordinate score_order)
open scoped RealInnerProductSpace

def hinge (f : Frame) (R l : ℝ) :=
  f.disk R ∩ (arc f 0 ∩ {z | |coord f (stereo z)+l/3| < l/10^9})

theorem hinge_open (f : Frame) (R l : ℝ) : IsOpen (hinge f R l) :=
  (f.disk_open _).inter ((arc_open _ _).inter (isOpen_lt
    (((continuous_const.inner stereo_continuous).add continuous_const).abs) continuous_const))

variable {f : Frame} {R l a : ℝ} {z : ℂ}

namespace Strip

variable (h : Strip f R l)
include h

theorem hinge_inside (hz : z ∈ hinge f R l) : z ∈ gate f 0 := by
  change coord f (stereo z) < 0
  linarith only [(abs_lt.mp (show |coord f (stereo z) + l / 3| < l / 10 ^ 9 from hz.2.2)).2,h.width.1]

theorem window_inside (hz : z ∈ window f (-l/3) (l/100)) :
    z ∈ f.disk R ∧ z ∈ gate f 0 := by
  have hd : ‖stereo z-Pivot.center f (-l/3)‖ < 2*(l/100) := hz
  constructor
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (Pivot.center f (-l/3)) _).trans_lt ?_
    rw [Pivot.center_base,abs_of_neg (by linarith only [h.width.1] : -l/3 < 0)]
    linarith only [hd,h.width.2,h.size.1]
  have hh := (near_coordinate f (stereo z) (-l/3)).trans_lt hd
  change ⟪f.tangent,stereo z⟫ < 0
  linarith only [(abs_lt.mp hh).2,h.width.1]

theorem window_arc (ha : -8 ≤ a) :
    region f R a 0 a ∩ window f (-l/3) (l/100) =
      arc f a ∩ window f (-l/3) (l/100) := by
  ext z
  refine and_congr_left fun hz => ?_
  exact region_gate ha le_rfl (h.window_inside hz).1 (h.window_inside hz).2

theorem hinge_tube (ha : a ∈ Icc (-5:ℝ) (-4))
    (hz : z ∈ hinge f R l) (hn : z ∉ region f R a 0 a) :
    stereo z ∈ tube f a a (-l/3) (l/100) := by
  have hh : between f a 0 (stereo z) :=
    ⟨le_of_not_gt (fun he => hn (.inl ⟨hz.1,.inr ⟨h.hinge_inside hz,he⟩⟩)),hz.2.1⟩
  have hp := h.width.1
  have hi : |a| ≤ 11 := abs_le.mpr (by constructor <;> linarith only [ha.1,ha.2])
  have hj := band_chord hi (by norm_num) (stereo_unit z)
    ((le_of_lt hz.1).trans (by linarith only [h.size.2])) hh
  have hk : ‖stereo z-f.base‖ ≤ 2*l := by
    rw [abs_of_neg (show coord f (stereo z) < 0 from h.hinge_inside hz)] at hj
    linarith only [hj,(abs_lt.mp (show |coord f (stereo z) + l / 3| < l / 10 ^ 9 from hz.2.2)).1,hp]
  have hs : |f.score a (stereo z)| < Pivot.Tent.width (l/100) := by
    have h₁ := hh.1
    have h₂ := hh.2
    rw [f.score_chord a (stereo_unit z)] at h₁ ⊢
    rw [f.score_chord 0 (stereo_unit z)] at h₂
    unfold Pivot.Tent.width
    apply abs_lt.mpr
    constructor <;> linarith only [h₁,h₂,
      mul_le_mul_of_nonneg_right ha.1 (sq_nonneg ‖stereo z-f.base‖),
      pow_le_pow_left₀ (norm_nonneg _) hk 2,sq_pos_of_pos hp]
  refine ⟨Metric.mem_ball.mpr ?_,hs,hs⟩
  rw [dist_eq_norm]
  refine (band_center hi (by norm_num) (stereo_unit z) hh).trans_lt ?_
  rw [neg_div,sub_neg_eq_add]
  linarith only [show |coord f (stereo z) + l / 3| < l / 10 ^ 9 from hz.2.2,pow_le_pow_left₀ (norm_nonneg _) hk 2,
    mul_le_mul_of_nonneg_right h.width.2 hp.le,
    mul_le_mul_of_nonneg_right h.size.2 hp.le,hp]

end Strip

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
