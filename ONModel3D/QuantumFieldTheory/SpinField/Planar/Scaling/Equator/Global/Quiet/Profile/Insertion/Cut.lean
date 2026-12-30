module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The smooth radial hole covers the full inner cube and its
restriction to lattice sites has exactly the flux normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open Critical Set Real
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped ContDiff

variable {u : ℝ} {x : Point 2}

theorem cut_mem (u : ℝ) (x : Point 2) : cut u x ∈ Icc (0:ℝ) 1 :=
  ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩

theorem cut_smooth (u : ℝ) : ContDiff ℝ ∞ (cut u) :=
  smoothTransition.contDiff.comp (contDiff_const.sub (Sphere.smooth_radius.div_const (4*u^2)))

theorem cut_neg (u : ℝ) (x : Point 2) : cut u (-x) = cut u x := by
  rw [cut,cut,Stress.Geometry.radius_neg]

theorem cut_one (hu : 0 < u) (hx : ‖x‖ ≤ u) : cut u x = 1 := by
  have h₁ := (Collision.Ring.radius_le_two_norm x).trans (mul_le_mul_of_nonneg_left hx zero_le_two)
  have h₂ : radius x^2 ≤ 4*u^2 :=
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2).trans_eq (by ring)
  exact smoothTransition.one_of_one_le (by
    linarith only [(div_le_one (by positivity : 0 < 4*u^2)).mpr h₂])

theorem cut_zero (hu : 0 < u) (hx : 4*u ≤ ‖x‖) : cut u x = 0 := by
  have h₁ : (4*u)^2 ≤ radius x^2 :=
    pow_le_pow_left₀ (by positivity) (hx.trans (Collision.norm_le_radius x)) 2
  have h₂ : 2 ≤ radius x^2/(4*u^2) := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith only [h₁,sq_nonneg u])
  exact smoothTransition.zero_of_nonpos (sub_nonpos.mpr h₂)

theorem cut_compact (hu : 0 < u) : HasCompactSupport (cut u) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (4*u)) fun x hx => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (cut_zero hu h.le)

namespace Frame

variable (F : Frame)

theorem position_eq (z : Site) : F.position z = Stress.position (spacing F.t) z := by
  funext i
  simp only [position,Count.dilation,Stress.position,spacing,exp_neg,div_eq_inv_mul]

theorem position_norm (z : Site) : ‖F.position z‖ = ‖z‖ / exp F.t := by
  have h : ‖Stress.position (spacing F.t) z‖ = (spacing F.t).val * ‖z‖ :=
    norm_sample_site (spacing F.t) z
  rw [position_eq,h]
  change exp (-F.t) * ‖z‖ = _
  rw [exp_neg,div_eq_inv_mul]

theorem position_add (z w : Site) : F.position (z+w) = F.position z + F.position w := by
  funext i
  simp [position,Count.dilation,add_div]

theorem position_neg (z : Site) : F.position (-z) = -F.position z := by
  funext i
  simp [position,Count.dilation,neg_div]

theorem position_zero : F.position 0 = 0 := by
  funext i
  simp [position,Count.dilation]

theorem clip_neg (u : ℝ) (z : Site) : F.clip u (-z) = F.clip u z := by
  rw [clip,clip,position_neg,cut_neg]

theorem clip_cut (hu : 0 < u) : Count.Cut (exp F.t) u (F.extent u) (F.clip u) := by
  have hp := exp_pos F.t
  have h₀ (z : Site) (hz : 8*(u*exp F.t) ≤ ‖z‖) : F.clip u z = 0 := by
    have h : 4*u ≤ ‖F.position z‖ := by
      rw [position_norm,le_div_iff₀ hp]
      linarith only [hz,mul_pos hu hp]
    rw [clip,cut_zero hu h,zero_mul]
  refine ⟨fun z hz => h₀ z ?_,?_,?_,h₀⟩
  · rw [mem_box_norm,not_le] at hz
    exact (Nat.le_ceil _).trans hz.le
  · intro z
    exact ⟨mul_nonneg (cut_mem _ _).1 (by positivity),
      mul_le_of_le_one_left (by positivity) (cut_mem _ _).2⟩
  intro z hz
  rw [clip,cut_one hu (by rwa [position_norm,div_le_iff₀ hp]),one_mul]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
