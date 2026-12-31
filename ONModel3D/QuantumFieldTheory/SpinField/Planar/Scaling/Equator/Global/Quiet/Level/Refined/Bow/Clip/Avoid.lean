module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Clip.Swipe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Chord.Stereo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Lift the two contact points to the sphere. Their separation
prevents either circular cut from changing the opposite shoulder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip

open Set Metric Real Biarc
open Latitude (widths)
open Bow.Fan (Chart reach zoom)
open Strong.Chord (distance_sq contract)

variable {C θ β w l r : ℝ} {g : Chart} {X Y : ℝ → Set ℂ} {p q : ℝ → ℂ}

theorem sphere_lower {x y : ℂ} (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 2) :
    dist x y ≤ 2*‖stereo x-stereo y‖ := by
  have ha : 4+‖x‖^2 ≤ 8 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hx 2]
  have hb : 4+‖y‖^2 ≤ 8 := by linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2]
  have hh := mul_le_mul ha hb (by positivity) (by norm_num)
  rw [dist_eq_norm,← sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*‖stereo x-stereo y‖),
    mul_pow,distance_sq,← mul_div_assoc,
    le_div_iff₀ (by positivity : 0 < (4+‖x‖^2)*(4+‖y‖^2))]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖x-y‖)]

namespace Setup

theorem separated (e : Setup C θ β w l g X Y) (hr : r ∈ widths) :
    50*l ≤ ‖stereo (tip θ g.start r) - stereo (tip θ g.finish r)‖ := by
  have hi := sphere_lower (e.tip_bound (.inl rfl) hr) (e.tip_bound (.inr rfl) hr)
  have hh := mul_le_mul_of_nonneg_right (zoom e.base hr).1
    (show 0 ≤ dist (g.start r) (g.finish r) from dist_nonneg)
  rw [show dist (tip θ g.start r) (tip θ g.finish r) =
      Level.orbit (θ,r)*dist (g.start r) (g.finish r) by
        rw [tip,tip,dist_smul₀,Real.norm_of_nonneg (orbit_pos (z := (θ,r)) ⟨e.base,hr⟩).le]] at hi
  linarith only [hi,hh,e.joint.separation r hr]

theorem outside (e : Setup C θ β w l g X Y) (hr : r ∈ widths)
    {x : ℂ} {z : Space} (hp : End g p)
    (hc : ‖stereo (tip θ p r) - z‖ ≤ (C/100)*w)
    (hn : ‖stereo (Level.orbit (θ,r) • x)-z‖ < l)
    (hf : C*w < ‖stereo (Level.orbit (θ,r) • x)-z‖) :
    Edge.deep 50000 w r < reach (g.start r) (g.finish r) x := by
  let y := Level.orbit (θ,r) • x
  have hm := mul_le_mul_of_nonneg_right e.cost e.tiny.1.le
  have hi (q : ℝ → ℂ) (hh : dist x (q r) ≤ 3*w) : ‖stereo y-stereo (tip θ q r)‖ ≤ 9*w := by
    have he := e.tip_close hr hh
    rw [dist_eq_norm] at he
    exact (contract _ _).trans he
  have hd : 3*w < dist x (p r) := by
    by_contra! hx
    have he := norm_sub_le_norm_sub_add_norm_sub (stereo y) (stereo (tip θ p r)) z
    change C*w < ‖stereo y-z‖ at hf
    linarith only [hi p hx,he,hc,hf,hm,e.tiny.1]
  have ho (q : ℝ → ℂ)
      (hh : 50*l ≤ ‖stereo (tip θ p r)-stereo (tip θ q r)‖) : 3*w < dist x (q r) := by
    by_contra! hx
    have h₁ := norm_sub_le_norm_sub_add_norm_sub (stereo (tip θ p r)) z (stereo (tip θ q r))
    have h₂ := norm_sub_le_norm_sub_add_norm_sub z (stereo y) (stereo (tip θ q r))
    rw [norm_sub_rev z (stereo y)] at h₂
    change ‖stereo y-z‖ < l at hn
    linarith only [hi q hx,hh,h₁,h₂,hc,hn,e.short,hm,e.tiny.1]
  refine lt_of_le_of_lt (e.cutters hr).outer ?_
  have ha := e.separated hr
  rcases hp with rfl|rfl
  · exact lt_min hd (ho _ ha)
  rw [norm_sub_rev] at ha
  exact lt_min (ho _ ha) hd

end Setup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Clip
end
