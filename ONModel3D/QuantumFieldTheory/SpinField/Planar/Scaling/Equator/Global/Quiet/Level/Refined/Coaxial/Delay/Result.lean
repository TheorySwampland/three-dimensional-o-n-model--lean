module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Delay.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A receiver at distance comparable to the strip scale has a positive
quadratic gap from the entire transverse chord. -/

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

private theorem chord_gap {x : Space} {w : ℝ} (ha : a ∈ Ioc (0:ℝ) (1/10^60))
    (hw : 0 < w) (hb : 10^60*a ≤ w) (hx : ‖x‖ = 1)
    (hd : w/10^20 ≤ ‖x-place a‖) : w^2/10^50 ≤ gap a x := by
  let h := √(1-a^2)
  have hp := ha.1
  have hh : h^2 = 1-a^2 := Real.sq_sqrt
    (by linarith only [pow_le_pow_left₀ hp.le ha.2 2])
  have ht : h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    linarith only [hh,sq_nonneg a]
  have hs : 0 ≤ h := Real.sqrt_nonneg _
  have hn : ‖place a‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,dot,Matrix.vec3_dotProduct]
    change h*h+(-a)*(-a)+0*0=1
    linarith only [hh]
  have he : ‖x-place a‖^2 = 2*h*gap a x + 2*a*(x 1+a) := by
    rw [norm_sub_sq_real,hx,hn,dot,Matrix.vec3_dotProduct]
    change 1^2-2*(x 0*h+x 1*(-a)+x 2*0)+1=2*h*(h-x 0)+2*a*(x 1+a)
    linarith only [hh]
  have hc : x 1+a ≤ ‖x-place a‖ := by
    have hu := (le_abs_self _).trans (component (x-place a) 1)
    rwa [PiLp.sub_apply,place,triple_one,sub_neg_eq_add] at hu
  have hi : w^2/10^50 ≤ h*gap a x := by
    linarith only [pow_le_pow_left₀ (by positivity) hd 2,he,
      mul_le_mul_of_nonneg_left hc hp.le,
      mul_le_mul_of_nonneg_right (by linarith only [hb,hd,hp] : 4*a ≤ ‖x-place a‖)
        (norm_nonneg (x-place a)),sq_nonneg w]
  have hg : 0 < gap a x := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hi) hs
  exact hi.trans (mul_le_of_le_one_left hg.le ht)

include p in
theorem Packet.delay (hr : r ∈ widths) (hz : z ∈ probe g r b U) :
    U ≤ |ordinate g r z| ∧ |Stack.level g r z| ≤ 2*b*|ordinate g r z| ∧
    (u+|ordinate g r z|)/10^20 ≤ ‖physical θ Q r z - place a‖ ∧
    (u+|ordinate g r z|)^2/10^50 ≤ gap a (physical θ Q r z) := by
  obtain ⟨h₁,h₂⟩ := p.probe_side hr hz
  have hu := p.lower.trans_le p.range.1
  have hd := p.probe_distance hr hz
  exact ⟨(show U ≤ -ordinate g r z by linarith only [h₁]).trans (neg_le_abs _),
    h₂,hd,chord_gap p.chord (by positivity)
      (p.small.trans (le_add_of_nonneg_right (abs_nonneg _))) (by
        rw [physical,LinearIsometryEquiv.norm_map,Stack.Portal.lift,stereo_unit]) hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
