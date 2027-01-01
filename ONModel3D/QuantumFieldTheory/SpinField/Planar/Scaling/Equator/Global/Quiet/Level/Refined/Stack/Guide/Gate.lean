module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Bearing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Speed
import Mathlib.Tactic.Linarith

/-! An angular cut along the moving preimage is detected by one continuous
scalar. In the upper open half, its zeros have the prescribed bearing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Portal (place)
open scoped Pointwise RealInnerProductSpace

variable {a b C h s r j θ : ℝ} {X Y : ℝ → Set ℂ} {g : Chart}
    {F : ℂ} {Q : Portal.Rigid}

open scoped ComplexConjugate

theorem gate {z : ℝ → ℂ} (hd : Sweep C h X Y g) (hz : ContinuousOn z widths)
    (hs : s ∈ Icc 0 π) :
    ∃ e : ℝ → ℝ, ContinuousOn e widths ∧ ∀ r ∈ widths,
      (z r ∈ half g r s ↔ 0 < e r) ∧
      (e r = 0 → 0 < ordinate g r (z r) → bearing g r (z r) = s) := by
  have cont {f : ℝ → ℂ} (hc : Bow.Fan.Steady C f) : ContinuousOn f widths := by
    have hh : LipschitzOnWith ⟨|C|,abs_nonneg C⟩ f widths := by
      refine lipschitzOnWith_iff_dist_le_mul.mpr fun r hr s hs => ?_
      rw [Real.dist_eq r s]
      exact (hc r hr s hs).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
    exact hh.continuousOn
  have hr : ContinuousOn (ray g) widths :=
    ((Buffer.smooth hd.radius).inv₀ fun r hr =>
      (lt_of_lt_of_le (by norm_num) (hd.rim r hr).size.1).ne').smul
      ((cont hd.start).sub (cont hd.center))
  have hc : ContinuousOn (fun r => localPoint g r (z r)) widths :=
    (hz.sub (cont hd.center)).mul (Complex.continuous_conj.comp_continuousOn hr)
  refine ⟨fun r => sin s*(localPoint g r (z r)).re - cos s*(localPoint g r (z r)).im,
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc)).sub
      (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hc)),?_⟩
  intro r _
  refine ⟨Iff.rfl,fun he hp => ?_⟩
  have hn : 0 < ‖localPoint g r (z r)‖ := norm_pos_iff.mpr fun h => by
    rw [ordinate_eq,h,Complex.zero_im] at hp
    exact lt_irrefl _ hp
  have hi := bearing_mem hp
  have ha : s ≤ bearing g r (z r) := le_of_not_gt fun h =>
    (show 0 < sin s*(localPoint g r (z r)).re - cos s*(localPoint g r (z r)).im
      from (half_mem hp hs).mpr h).ne he.symm
  apply le_antisymm _ ha
  by_contra! hh
  have ht := mul_pos hn (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hh)
    (by linarith only [hi.2,hs.1] : bearing g r (z r)-s < π))
  rw [bearing,sin_sub,mul_sub,← mul_assoc,← mul_assoc,Complex.norm_mul_sin_arg,
    Complex.norm_mul_cos_arg] at ht
  linarith only [he,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Guide
end
