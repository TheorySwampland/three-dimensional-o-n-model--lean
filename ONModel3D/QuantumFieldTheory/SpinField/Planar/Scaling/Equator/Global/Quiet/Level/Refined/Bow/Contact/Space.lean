module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Roots
import Mathlib.Tactic.Linarith

/-! The two diameter centres remain distinctly between the
pole and the middle centre before the limiting half turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Metric Set Real
open Bow.Fan (Data front back offset size)
open Latitude (widths)

variable {θ d u β w l r : ℝ}

private theorem factor {a b z t : ℝ} (ha : a ∈ Icc (2/25:ℝ) (1/2))
    (hb : b ∈ Ioc (0:ℝ) 1) (ht : 0 < w) (hh : 100*w^3 ≤ t) (he : z*b = 2*a*t) :
    2*w^3 ≤ z := by
  by_contra! hz
  have hp := pow_pos ht 3
  have hl := mul_le_mul ha.1 hh (by linarith only [hp]) (by linarith only [ha.1])
  linarith only [hl,hp,he,mul_lt_mul_of_pos_right hz hb.1,
    mul_le_mul_of_nonneg_left hb.2 hp.le]

namespace Panel

theorem front_space (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    2*w^3 ≤ Fan.size θ d r + offset θ d r - front θ d b u r := by
  have h := p.scene.view hr
  have hh : front θ d b u r ∈ Icc (2/25:ℝ) (1/2) := h.ray_bounds ..
  have he : front θ d b u r + Fan.size θ d r - offset θ d r ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hh.1,h.range.1,h.offset_bounds.2],
      by linarith only [hh.2,h.range.2,h.offset_bounds.1]⟩
  exact factor hh he p.pos (p.shift hr) (by linarith only [root_pos h b u])

theorem back_space (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    2*w^3 ≤ back θ d b u r - Fan.size θ d r + offset θ d r := by
  have h := p.scene.view hr
  have hh : back θ d b u r ∈ Icc (2/25:ℝ) (1/2) := h.ray_bounds ..
  have he : back θ d b u r + Fan.size θ d r + offset θ d r ∈ Ioc (0:ℝ) 1 :=
    ⟨by linarith only [hh.1,h.range.1,h.offset_bounds.1],
      by linarith only [hh.2,h.range.2,h.offset_bounds.2]⟩
  exact factor hh he p.pos (p.shift hr) (by linarith only [root_neg h b u])

theorem floor (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) (hu : u ≤ π/2) :
    Fan.size θ d r - offset θ d r/2 ≤ front θ d b u r ∧
      back θ d b u r ≤ Fan.size θ d r := by
  have h := p.scene.view hr
  have hc := cos_nonneg_of_mem_Icc
    (show u ∈ Icc (-(π/2)) (π/2) from ⟨by linarith only [p.scene.angle.1,pi_pos],hu⟩)
  have hf : 0 < front θ d b u r := h.exit_pos ..
  have hb : 0 < back θ d b u r := h.exit_pos ..
  constructor
  · apply (sq_le_sq₀ (show 0 ≤ Fan.size θ d r - offset θ d r/2 by linarith only [h.range.1,h.offset_bounds.2]) hf.le).mp
    linarith only [root_pos h b u,mul_nonneg (mul_pos hf h.offset_bounds.1).le hc,
      mul_le_mul_of_nonneg_right (show 2*offset θ d r ≤ Fan.size θ d r by
        linarith only [h.range.1,h.offset_bounds.2]) h.offset_bounds.1.le,sq_nonneg (offset θ d r)]
  apply (sq_le_sq₀ hb.le (show 0 ≤ Fan.size θ d r by linarith only [h.range.1])).mp
  linarith only [root_neg h b u,mul_nonneg (mul_pos hb h.offset_bounds.1).le hc,
    sq_nonneg (offset θ d r)]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
