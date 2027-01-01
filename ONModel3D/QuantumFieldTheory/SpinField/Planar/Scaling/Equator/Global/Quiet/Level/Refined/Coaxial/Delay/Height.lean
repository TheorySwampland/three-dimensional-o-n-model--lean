module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Delay.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Angle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Locate the marker relative to the diameter. -/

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

theorem lead_small : |lead s a b| ≤ 1/100 := by
  unfold lead
  split
  · norm_num
  rw [abs_of_pos p.active]
  linarith only [p.thin,p.chord.2]

theorem marker_size (hr : r ∈ widths) :
    Stack.size g r (lead s a b) ∈ Icc (2/25:ℝ) (3/4) := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have hk := pow_le_pow_left₀ (abs_nonneg _) p.lead_small 2
  rw [sq_abs] at hk
  have he : Stack.size g r (lead s a b)^2 = g.radius r^2 + lead s a b^2 :=
    Real.sq_sqrt (by positivity)
  constructor
  · apply le_of_sq_le_sq _ (Stack.size_pos hp _).le
    linarith only [he,pow_le_pow_left₀ (by norm_num) (p.wide.size r hr).1 2,
      sq_nonneg (lead s a b)]
  apply le_of_sq_le_sq _ (by norm_num)
  linarith only [he,pow_le_pow_left₀ hp.le (p.wide.size r hr).2 2,hk]

theorem marker_norm (hr : r ∈ widths) : ‖marker g s a b r‖ ≤ 1 := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have he := (p.move.rim r hr).start
  have hd : dist (marker g s a b r) (Stack.axis g r (lead s a b)) =
      Stack.size g r (lead s a b) := Stack.P_edge hp he _ _
  rw [← dist_zero_right]
  refine (dist_triangle _ (Stack.axis g r (lead s a b)) _).trans ?_
  rw [hd,dist_zero_right,Stack.axis]
  have hh := norm_add_le (g.center r) (lead s a b • Stack.normal g r)
  rw [norm_smul,Stack.normal_unit hp he,Real.norm_eq_abs,mul_one] at hh
  linarith only [hh,(p.marker_size hr).2,p.wide.small r hr,p.lead_small]

theorem marker_height (hr : r ∈ widths) :
    sin s/20-a ≤ ordinate g r (marker g s a b r) := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have he := (p.move.rim r hr).start
  have h := p.marker_size hr
  have hh : 0 ≤ lead s a b := by unfold lead; split; exact le_rfl; exact p.active.le
  have ha := p.chord.1
  have hx : s - angle s a = a/10^6 := by unfold angle; ring
  have hi := (abs_le.mp (abs_sin_sub_sin_le s (angle s a))).2
  rw [hx,abs_of_pos (by positivity)] at hi
  have hs := sin_nonneg_of_nonneg_of_le_pi p.first (p.mono.trans p.last)
  rw [marker,ordinate,Stack.P_height hp he]
  linarith only [hh,mul_le_mul_of_nonneg_left hi (le_trans (by norm_num) h.1),
    mul_le_mul_of_nonneg_right h.1 hs,mul_le_mul_of_nonneg_right h.2 ha.le,ha,hs]

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
