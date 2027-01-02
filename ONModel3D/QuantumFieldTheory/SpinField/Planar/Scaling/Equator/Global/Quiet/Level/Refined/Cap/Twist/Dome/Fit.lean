module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Hood
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A clipped terminal prefix fits in a fixed inner fraction of
its tangent disk. The inclusion holds even at the two angular seams. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}

local notation "d" => depth l w u t
local notation "B" => center q l w e
local notation "b₀" => origin q l w u t e
local notation "r₀" => radius l w u t
local notation "O" => ball b₀ r₀
local notation "A" => ball b₀ (r₀ + u/256)
local notation "I₀" => Ioo (1:ℝ) 2

namespace Basis

variable (h : Basis p q u w c l)
include h

theorem lateral (ht : t ∈ I₀) (he : ‖e‖ = 1)
    (hz : z ∈ ball e (multiplier t*w)) : dist (scale u t • z) e ≤ 130*w := by
  have hc : scale u t < 1 := by
    unfold scale
    linarith only [mul_lt_mul_of_pos_left ht.1 h.positive,h.positive]
  have hv := Exact.offset e hc
  rw [one_smul,he,mul_one] at hv
  refine (dist_triangle _ (scale u t • e) _).trans ?_
  rw [hv,dist_smul₀,Real.norm_of_nonneg (Exact.positive h.valid ht).le]
  have hh := mul_le_of_le_one_left (dist_nonneg (x := z) (y := e)) hc.le
  have hi : 1-scale u t ≤ w := by
    unfold scale
    linarith only [mul_lt_mul_of_pos_left ht.2 h.positive,h.positive,h.narrowest]
  linarith only [hh,hi,mem_ball.mp hz,
    mul_le_mul_of_nonneg_right (Exact.multiplier_range ht).2 h.width.le]

theorem fit (ht : t ∈ I₀) (he : ‖e‖ = 1)
    (hw : E ⊆ ball e (multiplier t*w)) (hb : E ⊆ ball 0 q) :
    E ⊆ ball b₀ (r₀ * ratio l c) := by
  have hs := Exact.positive h.valid ht
  apply (smul_set_subset_smul_set_iff₀ hs.ne').mp
  rw [h.mapped ht,Dome.radius,← mul_assoc,mul_div_cancel₀ _ hs.ne']
  rintro _ ⟨y,hy,rfl⟩
  apply h.scaled ht he _ (h.lateral ht he (hw hy))
  rw [norm_smul,Real.norm_of_nonneg hs.le]
  exact (mul_le_of_le_one_left (norm_nonneg y)
    (Exact.scale_range h.valid ht).2).trans (mem_ball_zero_iff.mp (hb hy)).le

theorem strict (ht : t ∈ I₀) (he : ‖e‖ = 1)
    (hw : E ⊆ ball e (multiplier t*w)) (hb : E ⊆ ball 0 q) :
    closure E ⊆ O :=
  (closure_mono (h.fit ht he hw hb)).trans (closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (mul_lt_of_lt_one_right (h.radius_pos ht)
      (ratio_range h.length h.lower).2)))

theorem charted (ht : t ∈ I₀) (he : ‖e‖ = 1) : O ⊆ outer q u t :=
  (ball_subset_ball (le_add_of_nonneg_right (div_pos h.positive
    (show (0:ℝ) < 256 by norm_num)).le)).trans (h.within ht he)

end Basis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
