module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distortion of a motion on a ball far from its pole. Local dilation
factors differ by at most two, and distances change by the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Matrix Metric
open Stress (Tensor)
open Stress.Geometry (radius_pos radius_smul radius_mulVec radius_neg)

/-- Balls for the Euclidean length. -/
def Ball (c : Point 2) (r : ℝ) : Set (Point 2) := {x | radius (x - c) < r}

variable {h : Motion} {c x y : Point 2} {r κ : ℝ}

theorem radius_nonneg (x : Point 2) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem radius_comm (x y : Point 2) : radius (x - y) = radius (y - x) := by
  rw [← radius_neg,neg_sub]

theorem radius_triangle (x y : Point 2) : radius (x + y) ≤ radius x + radius y :=
  Current.Multiple.radius_triangle x y

theorem radius_sub_le (x y z : Point 2) : radius (x - z) ≤ radius (x - y) + radius (y - z) := by
  rw [← sub_add_sub_cancel x y z]
  exact radius_triangle _ _

/-- A motion whose pole is far from a ball is almost a similarity there. -/
structure Far (h : Motion) (c : Point 2) (r κ : ℝ) : Prop where
  size : 0 < r
  factor : 64 ≤ κ
  far : κ * r ≤ radius (h.pole - c)

namespace Far

variable (hf : Far h c r κ)

include hf

theorem offset : 0 < radius (h.pole - c) :=
  (mul_pos (by linarith only [hf.factor]) hf.size).trans_le hf.far

theorem small : r ≤ radius (h.pole - c) / 64 := by
  have h₁ := hf.far
  have h₂ := mul_le_mul_of_nonneg_right hf.factor hf.size.le
  linarith only [h₁,h₂]

theorem center : c ≠ h.pole := by
  intro he
  have := hf.offset
  rw [he,sub_self] at this
  simp [radius] at this

theorem lower (hx : x ∈ Ball c r) : 63/64 * radius (h.pole - c) ≤ radius (x - h.pole) := by
  have h₁ := radius_sub_le h.pole x c
  have h₂ : radius (x - c) < r := hx
  have h₃ := hf.small
  rw [radius_comm h.pole x] at h₁
  linarith only [h₁,h₂,h₃]

theorem upper (hx : x ∈ Ball c r) : radius (x - h.pole) ≤ 65/64 * radius (h.pole - c) := by
  have h₁ := radius_sub_le x c h.pole
  have h₂ : radius (x - c) < r := hx
  have h₃ := hf.small
  rw [radius_comm c h.pole] at h₁
  linarith only [h₁,h₂,h₃]

theorem apart (hx : x ∈ Ball c r) : x ≠ h.pole := by
  intro he
  have := hf.lower hx
  rw [he,sub_self] at this
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  have h₁ := hf.offset
  rw [hz] at this
  linarith only [this,h₁]

theorem pole_off : h.pole ∉ Ball c r := fun hp => hf.apart hp rfl

theorem weight_upper (hx : x ∈ Ball c r) : h.weight x ≤ 2 * h.weight c := by
  have h₁ := hf.lower hx
  have h₀ := hf.offset
  have h₃ : 0 < radius (x - h.pole) := lt_of_lt_of_le (by positivity) h₁
  unfold Motion.weight
  rw [radius_comm c h.pole,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  have hs := h.pos
  nlinarith only [h₂,hs,sq_nonneg (radius (h.pole - c)),
    mul_le_mul_of_nonneg_left h₂ hs.le]

theorem weight_lower (hx : x ∈ Ball c r) : h.weight c ≤ 2 * h.weight x := by
  have h₁ := hf.upper hx
  have h₂ := hf.lower hx
  have h₀ := hf.offset
  have h₃ : 0 < radius (x - h.pole) := lt_of_lt_of_le (by positivity) h₂
  unfold Motion.weight
  rw [radius_comm c h.pole,mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
  have h₂ := pow_le_pow_left₀ (radius_nonneg _) h₁ 2
  have hs := h.pos
  nlinarith only [h₂,hs,sq_nonneg (radius (h.pole - c)),
    mul_le_mul_of_nonneg_left h₂ hs.le]

theorem image (hx : x ∈ Ball c r) : radius (h.map x - h.map c) < 2 * (h.weight c * r) := by
  have hc := Motion.weight_pos hf.center
  have hd := Motion.distance (hf.apart hx) hf.center
  have h₁ : radius (x - c) < r := hx
  have h₂ := hf.weight_upper hx
  refine lt_of_pow_lt_pow_left₀ 2 (by have := hf.size; positivity) ?_
  rw [hd]
  have h₃ := pow_lt_pow_left₀ h₁ (radius_nonneg _) two_ne_zero
  have h₄ : 0 < h.weight c * h.weight c := mul_pos hc hc
  calc
    _ ≤ (2 * h.weight c) * h.weight c * radius (x - c)^2 := by gcongr
    _ < (2 * h.weight c) * h.weight c * r^2 := by gcongr
    _ ≤ _ := by nlinarith only [h₄,mul_nonneg h₄.le (sq_nonneg r)]

theorem separate (hx : x ∈ Ball c r) (hy : y ∈ Ball c r) :
    h.weight c * radius (x - y) ≤ 2 * radius (h.map x - h.map y) := by
  have hc := Motion.weight_pos hf.center
  have hd := Motion.distance (hf.apart hx) (hf.apart hy)
  refine le_of_sq_le_sq ?_ (mul_nonneg two_pos.le (radius_nonneg _))
  rw [mul_pow,mul_pow 2,hd]
  have h₁ := hf.weight_lower hx
  have h₂ := hf.weight_lower hy
  have h₃ := mul_le_mul h₁ h₂ hc.le (mul_nonneg two_pos.le (Motion.weight_pos (hf.apart hx)).le)
  nlinarith only [mul_le_mul_of_nonneg_right h₃ (sq_nonneg (radius (x - y)))]

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
