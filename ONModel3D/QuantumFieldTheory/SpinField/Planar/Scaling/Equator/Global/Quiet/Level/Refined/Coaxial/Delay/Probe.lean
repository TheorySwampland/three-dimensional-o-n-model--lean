module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The negative receiver is beyond the shifted diameter. Its radial
deviation and distance from the origin are controlled there. -/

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

theorem probe_side (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    ordinate g r z < -U ∧ |Stack.level g r z| ≤ 2*b*|ordinate g r z| := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have he := (p.move.rim r hr).start
  have hi := (Stack.mem_shifted hp he).mp hz.1
  have hh := le_of_not_gt (fun h => hz.2 (subset_closure
    ((Stack.mem_last hp he).mpr h)))
  have h₁ := (le_max_left ..).trans hh
  have h₂ := (le_max_right ..).trans hh
  have hb := p.active
  have ho : ordinate g r z < -U := by
    by_contra! ht
    have hx := mul_nonneg (by positivity : 0 ≤ 2*b)
      (by linarith only [ht] : 0 ≤ ordinate g r z+U)
    rw [min_eq_left hx] at h₂
    linarith only [hi,h₂,hx]
  refine ⟨ho,?_⟩
  rw [abs_of_neg (by linarith only [ho,p.lower] : ordinate g r z < 0),abs_le]
  constructor <;> linarith only [h₁,hi,mul_pos hb p.lower]

theorem probe_norm (hr : r ∈ widths) (hz : z ∈ probe g r b U) : ‖z‖ ≤ 1 := by
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (p.wide.size r hr).1
  have hd : dist z (Stack.axis g r (-b)) < √(g.radius r^2 + (-b)^2 + 2*(-b)*U) := hz.1
  have hb : b ≤ 1/100 := by linarith only [p.thin,p.chord.2]
  have hx : √(g.radius r^2 + (-b)^2 + 2*(-b)*U) ≤ 3/4 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [pow_le_pow_left₀ hp.le (p.wide.size r hr).2 2,pow_le_pow_left₀ p.active.le hb 2,mul_pos p.active p.lower]⟩
  have ha : ‖Stack.axis g r (-b)‖ ≤ 1/4 := by
    unfold Stack.axis
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos p.active,
      Stack.normal_unit hp (p.move.rim r hr).start,mul_one]
    linarith only [p.wide.small r hr,hb]
  rw [← dist_zero_right]
  refine (dist_triangle z (Stack.axis g r (-b)) 0).trans ?_
  rw [dist_zero_right]
  linarith only [ha,hd,hx]

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
