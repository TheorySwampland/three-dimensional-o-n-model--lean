module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Enclose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both tangential cutoffs leave radial clearance for the central
comparison. Near an end the error in projecting the chord is
proportional to the remaining distance from the end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Biarc
open Journey (old fresh)
open scoped RealInnerProductSpace

variable {f k j : Frame} {p : ℝ × ℝ} {N U : Set ℂ} {w l b t a c e : ℝ} {z : ℂ}

theorem chord_shrink (h : Room w l b) (g : Arm f k a c w e N U) (hz : z ∈ U) (hn : z ∉ N)
    (ht : w-w/100 ≤ e*coord f (stereo z)) (hx : coord k (stereo z) < -l) :
    ‖stereo z-f.base‖ ≤ w-l/2 := by
  have hp := h.scale.1
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt (g.outside hz)
  have hi : -(w/30) ≤ coord k (stereo z) := by
    linarith only [ht,(abs_le.mp (g.frame.project hd)).1,hp,
      mul_le_mul_of_nonneg_right h.scale.2 hp.le]
  have ha := g.gap hz hn (by unfold start; linarith only [hi,hp])
  have hu := band_chord (g.frame.bend.trans (by norm_num)) g.bend (stereo_unit z)
    ((g.frame.near hd).trans (by linarith only [h.scale.2])) ha
  rw [abs_of_neg (hx.trans (neg_neg_of_pos h.length.1))] at hu
  have hv : ‖stereo z-k.base‖ ≤ w/10 := by linarith only [hi,hu]
  have hh := abs_real_inner_le_norm (k.base-f.base-w • k.tangent) (stereo z-k.base)
  have hk : ⟪k.tangent,stereo z-k.base⟫ = ⟪k.tangent,stereo z⟫ := by
    rw [inner_sub_right,k.tb,sub_zero]
  rw [inner_sub_left,real_inner_smul_left,hk] at hh
  have hj := (abs_le.mp (hh.trans
    (mul_le_mul_of_nonneg_right g.frame.chord_error (norm_nonneg _)))).2
  have he : stereo z-f.base = (stereo z-k.base)+(k.base-f.base) := by abel
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith only [h.length.2,hp]),he,norm_add_sq_real,
    g.frame.distance,real_inner_comm]
  unfold coord at hx hu
  have hd' := norm_nonneg (stereo z-k.base)
  linarith only [hj,mul_le_mul_of_nonneg_right hv hd',
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.scale.2 hp.le) hd',
    mul_le_mul_of_nonneg_left hu hp.le,mul_le_mul_of_nonneg_left hx.le hp.le,
    mul_nonneg hp.le hd',mul_nonneg hp.le h.length.1.le,sq_nonneg l]

theorem central_clearance (h : Room w l b) (g : Journey f p w t)
    (hz : z ∈ fresh f p w t) (hn : z ∉ old f p w)
    (ht : |coord f (stereo z)| ≤ w-w/100) :
    ‖stereo z-f.base‖ ≤ w-l/2 := by
  have hd : ‖stereo z-f.base‖ ≤ w := le_of_lt hz.1
  have hi := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have hl (a : ℝ) (ha : |a| ≤ 10) (hs : f.score a (stereo z) ≤ 0) :
      -(10*w^2) ≤ ⟪f.normal,stereo z⟫ := by
    rw [f.score_chord a (stereo_unit z)] at hs
    linarith only [hi,hs,sq_nonneg w,
      mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg ‖stereo z-f.base‖)]
  have hy : |⟪f.normal,stereo z⟫| ≤ 10*w^2 := by
    refine abs_le.mpr ⟨?_,g.upper hz⟩
    have hs : f.depth p (stereo z) ≤ 0 := le_of_not_gt (fun hh => hn ((g.old_mem hz.1).mpr hh))
    unfold Frame.depth at hs
    split at hs
    · exact hl _ g.launch.1 hs
    exact hl _ g.launch.2.1 hs
  have hh := Pivot.Tent.coordinate_bound f 0 (stereo z)
  rw [chord f.norm_base (stereo_unit z),abs_of_nonneg (by positivity),sub_zero,
    Pivot.center,zero_smul,add_zero] at hh
  unfold coord at ht
  linarith only [hi,hy,ht,hh,h.scale.1,h.length.2,
    mul_le_mul_of_nonneg_right h.scale.2 h.scale.1.le]

theorem stage_clearance (h : Room w l b) (g : Journey f p w t)
    (hk : Arm f k p.1 (pair w t p).1 w (-1) (old f p w) (fresh f p w t))
    (hj : Arm f j p.2 (pair w t p).2 w 1 (old f p w) (fresh f p w t))
    (hz : z ∈ stage k j (-l) (-l) (old f p w) (fresh f p w t))
    (hn : z ∉ old f p w) : radius z ≤ w-l/2 := by
  obtain ⟨hu,hx,hy⟩ := hz.resolve_left hn
  rw [radius,← g.north]
  by_cases ht : |coord f (stereo z)| ≤ w-w/100
  · exact central_clearance h g hu hn ht
  rcases lt_abs.mp (lt_of_not_ge ht) with hi|hi
  · exact chord_shrink h hj hu hn (by linarith only [hi]) hy
  exact chord_shrink h hk hu hn (by linarith only [hi]) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
