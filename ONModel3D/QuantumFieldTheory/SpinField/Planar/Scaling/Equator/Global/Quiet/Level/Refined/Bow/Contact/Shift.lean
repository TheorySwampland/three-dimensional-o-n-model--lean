module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Perpendicular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform separation of two distinct long support circles.
The metric cost of a replacement is measured at the smaller angular
scale, so even a quadratic displacement of the centre suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Bow.Fan (Data offset post along across)
open Latitude (widths)

variable {θ d r u w l β : ℝ}

namespace Panel

theorem separate (p : Panel θ d u β w l) (hr : r ∈ widths) :
    100*w^3 ≤ offset θ d r := by
  have h := p.scene.view hr
  linarith only [h.gap.1,p.size,p.width,p.scene.positive]

theorem transverse (p : Panel θ d u β w l) (hr : r ∈ widths) (hu : u ≤ π/2) :
    w^3 ≤ offset θ d r * sin u := by
  have h := p.scene.view hr
  have ht := Bow.sin_lower (show u ∈ Icc 0 (π/2) from ⟨p.scene.angle.1.le,hu⟩)
  linarith only [mul_le_mul h.gap.1 ht (half_pos p.scene.angle.1).le h.offset_bounds.1.le,
    p.width,p.scale,p.scene.positive]

theorem shift (p : Panel θ d u β w l) (hr : r ∈ widths) :
    100*w^3 ≤ offset θ d r * (1-cos u) := by
  have h := p.scene.view hr
  have hs := Bow.sin_lower (show u/2 ∈ Icc 0 (π/2) from
    ⟨(half_pos p.scene.angle.1).le,div_le_div_of_nonneg_right p.scene.angle.2 two_pos.le⟩)
  have hi : u^2/8 ≤ 1-cos u := by
    have he : cos u = 1-2*sin (u/2)^2 := by
      conv_lhs => rw [← show 2*(u/2) = u by ring,cos_two_mul]
      linarith only [sin_sq_add_cos_sq (u/2)]
    linarith only [he,pow_le_pow_left₀ (half_pos (half_pos p.scene.angle.1)).le hs 2]
  have ha := mul_le_mul p.scale p.opening p.scene.positive.le
    (mul_pos p.scene.turn.1 p.scene.angle.1).le
  have hb := mul_le_mul h.gap.1 hi (div_nonneg (sq_nonneg _) (by norm_num))
    h.offset_bounds.1.le
  linarith only [hb,ha,p.fits.spacing,sq_nonneg β]

end Panel

theorem along_bound (x y : ℂ) (b : ℝ) : |along x b - along y b| ≤ dist x y := by
  rw [← Fan.along_sub,dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),
    sq_abs,← Fan.across_sq (x-y) b]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem across_bound (x y : ℂ) (b : ℝ) : |across x b - across y b| ≤ dist x y := by
  rw [← Fan.across_sub,dist_eq_norm,← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),
    sq_abs,← Fan.across_sq (x-y) b]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem aside {b γ : ℝ} (p : Panel θ d u β w l) (hr : r ∈ widths) (hu : u ≤ π/2) :
    w^3 ≤ dist (post θ d (b-u) r) (γ • Fan.unit b) ∧
    w^3 ≤ dist (post θ d (b+u) r) (γ • Fan.unit b) := by
  have hi := p.transverse hr hu
  constructor
  · refine le_trans ?_ (across_bound _ _ b)
    rw [post,Fan.across_ray,Fan.across_ray,sub_self,sin_zero,mul_zero,sub_zero,
      show b-u-b = -u by ring,sin_neg,mul_neg,abs_neg]
    exact hi.trans (le_abs_self _)
  refine le_trans ?_ (across_bound _ _ b)
  rw [post,Fan.across_ray,Fan.across_ray,sub_self,sin_zero,mul_zero,sub_zero,add_sub_cancel_left]
  exact hi.trans (le_abs_self _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
