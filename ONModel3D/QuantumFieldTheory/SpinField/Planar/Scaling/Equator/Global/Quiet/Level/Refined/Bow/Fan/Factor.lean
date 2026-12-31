module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Aim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chart radii and distances of the centres from the pole.
The angle of the circle of centres stays below one milliradian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan

open Metric Set Real
open Latitude (belt widths widths_pos sin_pos_belt)
open Congruence (Aim)

def unit (u : ℝ) : ℂ := ⟨cos u,sin u⟩
def scale (θ d r : ℝ) := (cos r+cos θ)/(sin θ*(cos r+cos d))
def offset (θ d r : ℝ) := scale θ d r * sin d
def size (θ d r : ℝ) := scale θ d r * sin r

theorem unit_norm (u : ℝ) : ‖unit u‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow]
  change cos u*cos u + sin u*sin u = 1
  linarith only [sin_sq_add_cos_sq u]

theorem unit_le (u v : ℝ) : dist (unit u) (unit v) ≤ 2*|u-v| := by
  rw [Complex.dist_eq]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,two_mul]
  exact add_le_add (abs_cos_sub_cos_le _ _) (abs_sin_sub_sin_le _ _)

variable {θ d r : ℝ}

structure Data (θ d r : ℝ) : Prop where
  base : θ ∈ belt
  turn : d ∈ Ioc 0 (1/1000)
  radius : r ∈ widths

namespace Data

theorem cosine (h : Data θ d r) : 99/100 ≤ cos d := by
  linarith only [pow_le_pow_left₀ h.turn.1.le h.turn.2 2,one_sub_sq_div_two_le_cos (x := d)]

theorem valid (h : Data θ d r) : 0 < cos r+cos d := by
  linarith only [h.cosine,Aim.cos_width h.radius]

theorem factor (h : Data θ d r) : scale θ d r ∈ Icc (2/5) (3/5) := by
  have hp := mul_pos (sin_pos_belt h.base) h.valid
  have hc := abs_le.mp (Aim.cos_bound h.base)
  constructor
  · rw [scale,le_div_iff₀ hp]
    linarith only [hc.1,Aim.cos_width h.radius,cos_le_one d,
      mul_le_of_le_one_left h.valid.le (sin_le_one θ)]
  rw [scale,div_le_iff₀ hp]
  linarith only [hc.2,h.cosine,cos_le_one r,
    mul_le_mul_of_nonneg_right (Aim.sin_lower h.base) h.valid.le]

theorem gap (h : Data θ d r) : offset θ d r ∈ Icc (d/5) d := by
  have hs := sin_lower (show d ∈ Icc 0 (π/2) from
    ⟨h.turn.1.le,by linarith only [h.turn.2,pi_gt_three]⟩)
  have hp := h.turn.1
  constructor
  · unfold offset
    linarith only [mul_le_mul h.factor.1 hs (half_pos hp).le (by linarith only [h.factor.1])]
  exact (mul_le_of_le_one_left ((half_pos hp).le.trans hs)
    (h.factor.2.trans (by norm_num))).trans (sin_le hp.le)

theorem range (h : Data θ d r) : size θ d r ∈ Icc (9/100) (1/3) := by
  have hs := sin_lower (show r ∈ Icc 0 (π/2) from
    ⟨(widths_pos h.radius).le,by linarith only [h.radius.2,pi_gt_three]⟩)
  unfold size
  have hl := mul_le_mul h.factor.1 hs (half_pos (widths_pos h.radius)).le
    (by linarith only [h.factor.1])
  have hu := mul_le_mul h.factor.2 (Aim.sin_width h.radius) (Latitude.widths_sin h.radius).le
    (by norm_num)
  exact ⟨by linarith only [hl,h.radius.1],by linarith only [hu]⟩

theorem safe (h : Data θ d r) (u : ℝ) : (Aim.mark d u).Safe :=
  Aim.mark_safe h.base (mem_insert_of_mem _ ⟨h.turn.1.le,by linarith only [h.turn.2]⟩)

theorem disk (h : Data θ d r) (u : ℝ) :
    cap (θ,r) d u = ball (offset θ d r • unit u) (size θ d r) := by
  rw [← Aim.mark_cut,Aim.cut_eq (h.safe u) h.base h.radius]
  have he : (Aim.mark d u).w = sin d • unit u := by
    apply Complex.ext <;> simp only [Aim.mark,unit,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  rw [he,← mul_smul]
  rfl

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Fan
end
