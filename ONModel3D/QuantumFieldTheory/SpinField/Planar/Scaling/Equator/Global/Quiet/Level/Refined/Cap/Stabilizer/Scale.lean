module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Coordinate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On each pencil the inverse scale is bounded and increases with the radius. The new centers stay near the image of the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric
open Corner (circle flip)
open EuclideanGeometry (inversion)
open Refined.Congruence (Coordinate Ruler Pencil OpenChart)
open Refined.Cell (envelope)
open scoped Topology

variable {p w x y z : ℂ} {r t b u s : ℝ}

namespace Distant

variable (h : Distant p w r b)
include h

theorem scale (hx : dist x w ≤ 6) (ht : t ∈ Ioc (0:ℝ) 12) :
    1/2 ≤ r^2 / power p x t ∧ r^2 / power p x t ≤ 2 := by
  have hp := power_pos ht.1 (ht.2.trans_lt (h.remote hx))
  obtain ⟨hl,hu⟩ := h.distances hx
  have hr := h.pos
  have h₂ : (10^5:ℝ)^2 ≤ r^2 := pow_le_pow_left₀ (by norm_num) h.large _
  rw [le_div_iff₀ hp,div_le_iff₀ hp,power]
  constructor
  · linarith only [pow_le_pow_left₀ dist_nonneg hu 2,sq_nonneg t,h₂]
  linarith only [pow_le_pow_left₀ (by positivity) hl 2,pow_le_pow_left₀ ht.1.le ht.2 2,h₂]

theorem spread (hx : dist x w ≤ 6) (ht : t ∈ Ioc (0:ℝ) 12) (hs : s ∈ Ioc (0:ℝ) 12)
    (hle : t ≤ s) : s-t ≤ 2*(size p r x s-size p r x t) := by
  have hp := power_pos hs.1 (hs.2.trans_lt (h.remote hx))
  have hh : power p x s ≤ power p x t :=
    sub_le_sub_left (pow_le_pow_left₀ ht.1.le hle 2) _
  have hv := div_le_div_of_nonneg_left (sq_nonneg r) hp hh
  unfold size
  linarith only [mul_le_mul_of_nonneg_right hv hs.1.le,
    mul_le_mul_of_nonneg_right (h.scale hx ht).1 (sub_nonneg.mpr hle)]

theorem center_close (hx : dist x w ≤ 6) (ht : t ∈ Ioc (0:ℝ) 12) :
    dist (center p r x t) (circle p r x) ≤ 1 := by
  have hp := power_pos ht.1 (ht.2.trans_lt (h.remote hx))
  have hd := ht.1.trans (ht.2.trans_lt (h.remote hx))
  have he : r^2/power p x t - r^2*(dist x p^2)⁻¹ =
      (r^2/power p x t)*t^2/dist x p^2 := by
    unfold power at hp ⊢
    field_simp
    ring
  have hm : (r^2/power p x t)*t^2 ≤ dist x p := by
    have hv := mul_le_mul (h.scale hx ht).2 (pow_le_pow_left₀ ht.1.le ht.2 2)
      (sq_nonneg t) zero_le_two
    linarith only [hv,(h.distances hx).1,h.large]
  rw [center,circle,dist_eq_norm,add_sub_add_left_eq_sub,Corner.flip_eq,smul_smul,
    ← dist_eq_norm x p,← sub_smul,he,norm_smul,← dist_eq_norm,Real.norm_of_nonneg (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,sq (dist x p)]
  exact mul_le_mul_of_nonneg_right hm hd.le

theorem size_bound (hx : dist x w ≤ 6) (ht : t ∈ Ioc (0:ℝ) 12) :
    t ≤ 2*size p r x t ∧ size p r x t ≤ 24 := by
  unfold size
  constructor
  · linarith only [mul_le_mul_of_nonneg_right (h.scale hx ht).1 ht.1.le]
  exact (mul_le_mul (h.scale hx ht).2 ht.2 ht.1.le zero_le_two).trans (by norm_num)

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
