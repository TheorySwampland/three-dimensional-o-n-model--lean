module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Basis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Undo the common contraction. Both the terminal disk and its
enlargement remain in the common finite chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}

def origin (q l w u t : ℝ) (e : ℂ) := (scale u t)⁻¹ • center q l w e

def radius (l w u t : ℝ) := depth l w u t / scale u t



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

theorem radius_pos (ht : t ∈ I₀) : 0 < r₀ :=
  div_pos (h.thick ht) (Exact.positive h.valid ht)

theorem mapped (ht : t ∈ I₀) (e : ℂ) (r : ℝ) :
    scale u t • ball (origin q l w u t e) r =
      ball (center q l w e) (scale u t * r) := by
  have hp := Exact.positive h.valid ht
  rw [origin,smul_ball hp.ne',smul_inv_smul₀ hp.ne',Real.norm_of_nonneg hp.le]

theorem mapped_hood (ht : t ∈ I₀) (e : ℂ) :
    scale u t • ball (origin q l w u t e) r₀ =
      ball (center q l w e) d := by
  rw [h.mapped ht,Dome.radius,mul_div_cancel₀ _ (Exact.positive h.valid ht).ne']

theorem clearance (ht : t ∈ I₀) (he : ‖e‖ = 1) :
    ‖b₀‖ + (r₀ + u/256) < chart q u t := by
  have hs := Exact.positive h.valid ht
  have hu := h.positive
  rw [origin,norm_smul,norm_inv,Real.norm_of_nonneg hs.le,center,norm_smul,
    Real.norm_of_nonneg h.factor.1,he,mul_one,inv_mul_eq_div,Dome.radius,chart,
    lt_div_iff₀ hs,add_mul,add_mul,div_mul_cancel₀ _ hs.ne',div_mul_cancel₀ _ hs.ne']
  unfold depth reach
  linarith only [hu,mul_lt_mul_of_pos_left ht.1 hu,mul_le_mul_of_nonneg_left
    (Exact.scale_range h.valid ht).2 hu.le]

theorem within (ht : t ∈ I₀) (he : ‖e‖ = 1) : A ⊆ outer q u t := by
  intro y hy
  have ht' := dist_triangle y b₀ 0
  rw [dist_zero_right,dist_zero_right] at ht'
  exact mem_ball_zero_iff.mpr (by linarith only [ht',mem_ball.mp hy,h.clearance ht he])

theorem bounded (ht : t ∈ I₀) : r₀ ≤ 2*(l+1)*w := by
  have hp := h.length
  have hw := h.width
  rw [Dome.radius,div_le_iff₀ (Exact.positive h.valid ht)]
  have hm := mul_le_mul_of_nonneg_left (Exact.scale_range h.valid ht).1
    (show 0 ≤ (l+1)*w by positivity)
  linarith only [hm,h.small ht]

theorem nearby (ht : t ∈ I₀) (he : ‖e‖ = 1) : dist b₀ e ≤ (l+1)*w := by
  have hs := Exact.positive h.valid ht
  have hq : q-l*w < scale u t := by
    have hp := mul_pos h.length h.width
    unfold scale
    linarith only [h.margin,mul_lt_mul_of_pos_left ht.2 h.positive,h.positive,hp]
  have hi : (scale u t)⁻¹*(q-l*w) < 1 := by rwa [inv_mul_eq_div,div_lt_one hs]
  rw [origin,center,smul_smul,show dist (((scale u t)⁻¹*(q-l*w)) • e) e =
    (1-(scale u t)⁻¹*(q-l*w))*‖e‖ by simpa only [one_smul] using Exact.offset e hi,
    he,mul_one]
  have hh : q-l*w ≤ (scale u t)⁻¹*(q-l*w) := le_mul_of_one_le_left h.factor.1
    (one_le_inv₀ hs |>.mpr (Exact.scale_range h.valid ht).2)
  linarith only [hh,h.order,h.inside,h.narrowest]

end Basis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
