module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Delay.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In interior strips the marker is high. At the two ends the receiver cut
itself supplies separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Real Metric Biarc
open Bow.Fan (Chart Sweep Wide)
open Latitude (widths)
open Refined.Stack (ordinate probe)
open Stack.Portal (Rigid place)
open scoped RealInnerProductSpace

variable {g : Chart} {X Y : ℝ → Set ℂ} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ}
    {E C β θ a b U u s t ε r : ℝ} {z : ℂ}
    (p : Packet E C β θ a b U u s t ε g X Y Q T V M N)

namespace Packet

include p

theorem probe_far (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    u+|ordinate g r z| ≤ 1000*‖z-marker g s a b r‖ := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have hh := abs_real_inner_le_norm (Stack.normal g r)
    ((marker g s a b r - g.center r)-(z-g.center r))
  rw [Stack.normal_unit hp (p.move.rim r hr).start,one_mul,inner_sub_right,
    sub_sub_sub_cancel_right,norm_sub_rev] at hh
  change |ordinate g r (marker g s a b r)-ordinate g r z| ≤ ‖z-marker g s a b r‖ at hh
  have hx := (p.probe_side hr hz).1
  rw [abs_of_neg (by linarith only [hx,p.lower] : ordinate g r z < 0)]
  have hs := sin_nonneg_of_nonneg_of_le_pi p.first (p.mono.trans p.last)
  rcases p.far with h|h
  · linarith only [(abs_le.mp hh).2,hx,p.marker_height hr,hs,h,p.small,p.lower]
  have hv : u/4 ≤ sin s := by
    rcases le_total s (π/2) with he|he
    · linarith only [Bow.sin_lower ⟨p.first,he⟩,h.trans (min_le_left ..)]
    rw [← sin_pi_sub s]
    have hy : π-s ∈ Icc 0 (π/2) := ⟨sub_nonneg.mpr (p.mono.trans p.last),by linarith only [he]⟩
    linarith only [Bow.sin_lower hy,h.trans (min_le_right ..),p.mono]
  linarith only [(abs_le.mp hh).2,hx,p.marker_height hr,hv,p.small,p.lower,p.range.1]

theorem probe_distance (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    (u+|ordinate g r z|)/10^20 ≤ ‖physical θ Q r z - place a‖ := by
  let v := orbit (θ,r)
  let y := marker g s a b r
  have ho : v ∈ Icc (1:ℝ) 3 := Bow.Fan.zoom p.tilt hr
  have hb (w : ℂ) (hw : ‖w‖ ≤ 1) : 4+‖v • w‖^2 ≤ 13 := by
    rw [norm_smul,Real.norm_of_nonneg (zero_le_one.trans ho.1)]
    linarith only [pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans ho.1) (norm_nonneg _))
      (mul_le_mul ho.2 hw (norm_nonneg _) (by norm_num)) 2]
  have hq : (4+‖v • z‖^2)*(4+‖v • y‖^2) ≤ 13*13 :=
    mul_le_mul (hb z (p.probe_norm hr hz)) (hb y (p.marker_norm hr)) (by positivity) (by norm_num)
  have hh : ‖z-y‖ ≤ 4*‖stereo (v • z) - stereo (v • y)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Strong.Chord.distance_sq,
      ← mul_div_assoc,le_div_iff₀ (by positivity),← smul_sub,norm_smul v (z-y),
      Real.norm_of_nonneg (zero_le_one.trans ho.1),mul_pow]
    linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg ‖z-y‖),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one ho.1 2) (sq_nonneg ‖z-y‖),
      sq_nonneg ‖z-y‖]
  rw [physical,← p.view.point r hr,← map_sub,LinearIsometryEquiv.norm_map]
  change _ ≤ ‖stereo (v • z) - stereo (v • y)‖
  have hi : u+|ordinate g r z| ≤ 1000*‖z-y‖ := p.probe_far hr hz
  linarith only [hh,hi,norm_nonneg (stereo (v • z) - stereo (v • y))]

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
