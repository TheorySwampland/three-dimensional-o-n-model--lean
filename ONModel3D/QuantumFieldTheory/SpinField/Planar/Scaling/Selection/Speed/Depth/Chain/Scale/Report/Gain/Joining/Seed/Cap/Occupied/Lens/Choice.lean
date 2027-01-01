module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Uniform margins for the normalization of the reflected cap.
The grid scale is comparable to the old radius. Its recentered
chart leaves room on both sides of the new equator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Spherical
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Stress.Geometry (radius_smul radius_neg)
open scoped Classical

local notation "length₀" => QFTInfra.Foundation.radius

variable {κ : Type} {F : Frame κ} {c : Point 2} {r : ℝ}

def margin (F : Frame κ) := 1/(8*F.period)

theorem margin_pos (F : Frame κ) : 0 < margin F :=
  div_pos one_pos (mul_pos (by norm_num) F.period_pos)

theorem margin_le (F : Frame κ) : margin F ≤ 1/8 := by
  exact one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 8)
    (by linarith only [F.period_gt])

structure View (F : Frame κ) (c : Point 2) (r : ℝ) where
  pole : Point 2
  center : length₀ c ≤ 1
  pos : 0 < r
  small : r ≤ margin F
  inside : length₀ (pole-c) ≤ r
  balance : (projection F c r).val*r*(4+length₀ pole^2) = 2*(r^2-length₀ (pole-c)^2)

def choose (F : Frame κ) (hc : length₀ c ≤ 1) (hr : 0 < r) (hs : r ≤ margin F) :
    View F c r := by
  let h := balance F hc hr
  exact ⟨h.choose,hc,hr,hs,h.choose_spec.1,h.choose_spec.2⟩

namespace View

variable (v : View F c r)

def scale (_ : View F c r) := projection F c r

def shift := -(v.scale.val • v.pole + (2/r) • (v.pole-c))

def pose : Sphere := (v.shift,v.scale)

theorem quantized : ∃ n : ℤ, v.scale.val = F.period^n :=
  ⟨F.octave (2*r/(4+length₀ c^2)),rfl⟩

theorem upper : v.scale.val ≤ r/2 := (projection_window F v.center v.pos).2.1

theorem lower : r ≤ 3*F.period*v.scale.val := (projection_window F v.center v.pos).2.2

theorem margin_scale : margin F * r ≤ 3/8*v.scale.val := by
  have hp := F.period_pos
  rw [margin,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [v.lower]

theorem pole_bound : length₀ v.pole ≤ 2 := by
  have h := Mobius.radius_sub_le v.pole c 0
  rw [sub_zero,sub_zero] at h
  linarith only [h,v.inside,v.center,v.small,margin_le F]

theorem room : length₀ (v.pole-c) + v.scale.val ≤ r := by
  have he : 4*(v.scale.val*r) ≤ 2*(r^2-length₀ (v.pole-c)^2) := by
    rw [← v.balance]
    change 4*(v.scale.val*r) ≤ v.scale.val*r*(4+length₀ v.pole^2)
    linarith only [mul_nonneg (mul_pos v.scale.property v.pos).le (sq_nonneg (length₀ v.pole))]
  apply le_of_mul_le_mul_right _ v.pos
  linarith only [he,sq_nonneg (r-length₀ (v.pole-c))]

theorem shift_bound : length₀ v.shift + 4*margin F ≤ 2 := by
  have hr := v.pos
  rw [shift,radius_neg]
  have he := Mobius.radius_triangle (v.scale.val • v.pole) ((2/r) • (v.pole-c))
  rw [radius_smul v.scale.property.le,radius_smul (by positivity)] at he
  refine (add_le_add he le_rfl).trans ?_
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul,add_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ hr.ne']
  have h₁ : v.scale.val * length₀ v.pole * r ≤ margin F * r := by
    refine mul_le_mul_of_nonneg_right ?_ hr.le
    exact (mul_le_mul_of_nonneg_left v.pole_bound v.scale.property.le).trans
      (le_trans (by linarith only [v.upper] : v.scale.val * 2 ≤ r) v.small)
  have h₂ : 0 < v.scale.val := v.scale.property
  have h₃ : 5*margin F*r ≤ 2*v.scale.val := by linarith only [v.margin_scale,h₂]
  linarith only [h₁,h₃,v.room]

end View

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
