module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometry of one reflected image. The composition of a motion, a
reflection and the inverse motion moves the ball away from itself by
about twice the distance of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Metric Matrix
open Stress (Tensor)
open Stress.Geometry (radius_pos radius_smul radius_neg radius_mulVec)
open Current.SpinOne (inversion_similar inversion_neg)

namespace Motion

variable {h k : Motion} {c x : Point 2}

theorem comp_pole (hk : k.pole ≠ h.base) : (comp k h hk).pole = h.inverse.map k.pole := by
  change h.pole + shift k h = h.pole + h.scale • h.frame.transpose *ᵥ inversion (k.pole - h.base)
  have ho : h.frame.transpose.transpose * h.frame.transpose = 1 := by
    rw [transpose_transpose]; exact h.frame_right
  rw [shift,← inversion_neg,← smul_neg,← mulVec_neg,neg_sub,
    inversion_similar ho (inv_pos.mpr h.pos),inv_inv]

/-- The exact distance of an image from the image of the center. -/
theorem length (hc : c ≠ h.pole) (hx : x ≠ h.pole) (h₀ : h.map c = 0) :
    radius (h.map x) * radius (x - h.pole) =
      h.weight c * radius (c - h.pole) * radius (x - c) := by
  have h₁ := offset hc
  have h₂ := offset hx
  have hd := distance hx hc
  rw [h₀,sub_zero] at hd
  refine (pow_left_inj₀ (mul_nonneg (radius_nonneg _) h₂.le) (mul_nonneg (mul_nonneg
    (weight_pos hc).le h₁.le) (radius_nonneg _)) two_ne_zero).mp ?_
  rw [mul_pow,hd]
  unfold weight
  field_simp

theorem base_length (hc : c ≠ h.pole) (h₀ : h.map c = 0) :
    radius h.base = h.weight c * radius (c - h.pole) := by
  have h₁ := offset hc
  have h₂ := map_offset hc
  rw [h₀,zero_sub,radius_neg] at h₂
  rw [h₂,weight]
  field_simp

/-- The same formula for the inverse. -/
theorem inverse_length (hc : c ≠ h.pole) (h₀ : h.map c = 0) {y : Point 2} (hy : y ≠ h.base) :
    radius (h.inverse.map y - c) * radius (y - h.base) = radius (c - h.pole) * radius y := by
  have hb : h.map c ≠ h.inverse.pole := map_ne hc
  have h₁ := offset hc
  have h₂ : 0 < radius (y - h.base) := radius_pos (sub_ne_zero.mpr hy)
  have hd := distance (h := h.inverse) (x := y) (y := h.map c) hy hb
  rw [inverse_map hc,h₀,sub_zero] at hd
  have hw := inverse_weight hc
  rw [h₀] at hw
  refine (pow_left_inj₀ (mul_nonneg (radius_nonneg _) h₂.le) (mul_nonneg h₁.le (radius_nonneg _))
    two_ne_zero).mp ?_
  rw [mul_pow,hd]
  have hw' : h.inverse.weight 0 = (h.weight c)⁻¹ := eq_inv_of_mul_eq_one_left hw
  rw [hw']
  change h.scale / radius (y - h.base)^2 * _ * _ * _ = _
  unfold weight
  have hs := h.pos
  field_simp

end Motion

theorem Motion.inverse_inverse (h : Motion) : h.inverse.inverse = h := by
  cases h
  simp only [Motion.inverse,transpose_transpose]

theorem turn_length (x : Point 2) {s : ℝ} (hs : 0 ≤ s) :
    2*s - radius x ≤ radius (turn s x) ∧ radius (turn s x) ≤ 2*s + radius x := by
  have h₀ : radius (turn s 0) = 2*s := by
    have he : turn s 0 = (2*s) • up := by
      rw [turn_eq,mulVec_zero,zero_add,up,← Pi.single_smul,smul_eq_mul,mul_one]
    rw [he,radius_smul (by positivity),radius_up,mul_one]
  have h₁ := radius_sub_le (turn s x) (turn s 0) 0
  have h₂ := radius_sub_le (turn s 0) (turn s x) 0
  rw [radius_turn,sub_zero,sub_zero,sub_zero,h₀] at h₁
  rw [radius_turn,zero_sub,radius_neg,sub_zero,sub_zero,h₀] at h₂
  exact ⟨by linarith only [h₂],by linarith only [h₁]⟩

/-- The data of one crossing. The motion is centered, its pole is far
away, and the plane has the height `λ S` in the image. -/
structure Crossing (h : Motion) (c : Point 2) (r S : ℝ) : Prop where
  center : h.map c = 0
  size : 0 < r
  low : 4096 * r ≤ S
  high : 64 * S ≤ radius (h.pole - c)

namespace Crossing

variable {h : Motion} {c x y : Point 2} {r S : ℝ} (d : Crossing h c r S)

include d

theorem positive : 0 < S := (mul_pos (by norm_num) d.size).trans_le d.low

theorem far_pole : 0 < radius (c - h.pole) := by
  rw [radius_comm]
  exact (mul_pos (by norm_num) d.positive).trans_le d.high

theorem ne : c ≠ h.pole := by
  intro he
  have := d.far_pole
  rw [he,sub_self] at this
  simp [radius] at this

theorem scale : 0 < h.weight c := Motion.weight_pos d.ne

theorem far : Far h c S 64 := ⟨d.positive,le_rfl,d.high⟩

theorem point (hx : radius (x - c) ≤ S) : x ≠ h.pole ∧
    radius (h.map x) ≤ 64/63 * (h.weight c * radius (x - c)) := by
  have h₁ := radius_sub_le h.pole x c
  have h₂ := d.high
  have h₃ := d.positive
  rw [radius_comm h.pole x] at h₁
  have h₄ : 63/64 * radius (c - h.pole) ≤ radius (x - h.pole) := by
    rw [radius_comm c]
    linarith only [h₁,h₂,hx]
  have hD := d.far_pole
  have hne : x ≠ h.pole := by
    rintro rfl
    rw [sub_self] at h₄
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    linarith only [h₄,hz,hD]
  refine ⟨hne,?_⟩
  have he := Motion.length d.ne hne d.center
  have h₅ := mul_le_mul_of_nonneg_left h₄ (radius_nonneg (h.map x))
  rw [he] at h₅
  have h₆ : (63/64 * radius (h.map x)) * radius (c - h.pole) ≤
      (h.weight c * radius (x - c)) * radius (c - h.pole) := by linarith only [h₅]
  have := le_of_mul_le_mul_right h₆ hD
  linarith only [this]

/-- Images of points which are not too far have an exact enough preimage. -/
theorem preimage (hy : radius y ≤ 4 * (h.weight c * S)) : y ≠ h.base ∧
    16 * radius y ≤ 17 * (h.weight c * radius (h.inverse.map y - c)) ∧
    15 * (h.weight c * radius (h.inverse.map y - c)) ≤ 16 * radius y := by
  have hD := d.far_pole
  have hw := d.scale
  have hb := Motion.base_length d.ne d.center
  have h₁ : 64 * (h.weight c * S) ≤ radius h.base := by
    rw [hb,radius_comm]
    have := mul_le_mul_of_nonneg_left d.high hw.le
    linarith only [this]
  have h₂ := radius_sub_le h.base y 0
  have h₃ := radius_sub_le y 0 h.base
  rw [sub_zero,sub_zero,radius_comm h.base y] at h₂
  rw [sub_zero,zero_sub,radius_neg] at h₃
  have hpos : 0 < h.weight c * S := mul_pos hw d.positive
  have h₄ : 15 * radius h.base ≤ 16 * radius (y - h.base) := by linarith only [h₁,h₂,hy]
  have h₅ : 16 * radius (y - h.base) ≤ 17 * radius h.base := by linarith only [h₁,h₃,hy]
  have hne : y ≠ h.base := by
    rintro rfl
    linarith only [hy,h₁,hpos]
  have he := Motion.inverse_length d.ne d.center hne
  refine ⟨hne,?_,?_⟩
  · have h₆ := mul_le_mul_of_nonneg_left h₅ (radius_nonneg (h.inverse.map y - c))
    rw [hb] at h₆
    refine le_of_mul_le_mul_right ?_ hD
    linarith only [h₆,he]
  · have h₆ := mul_le_mul_of_nonneg_left h₄ (radius_nonneg (h.inverse.map y - c))
    rw [hb] at h₆
    refine le_of_mul_le_mul_right ?_ hD
    linarith only [h₆,he]

/-- The reflected image leaves the ball. -/
theorem outside (hx : radius (x - c) ≤ S/2) :
    turn (h.weight c * S) (h.map x) ≠ h.base ∧
      4/3 * S < radius (h.inverse.map (turn (h.weight c * S) (h.map x)) - c) := by
  have hS := d.positive
  have hw := d.scale
  have hs := mul_pos hw hS
  obtain ⟨_,h₁⟩ := d.point (hx.trans (half_le_self hS.le))
  have h₂ := mul_le_mul_of_nonneg_left hx hw.le
  obtain ⟨h₃,h₄⟩ := turn_length (h.map x) hs.le
  obtain ⟨h₅,h₆,_⟩ := d.preimage (y := turn (h.weight c * S) (h.map x))
    (by linarith only [h₁,h₂,h₄,hs])
  refine ⟨h₅,lt_of_mul_lt_mul_left ?_ hw.le⟩
  linarith only [h₁,h₂,h₃,h₆,hs]

theorem outside_center :
    7/4 * S < radius (h.inverse.map (turn (h.weight c * S) 0) - c) ∧
      radius (h.inverse.map (turn (h.weight c * S) 0) - c) < 9/4 * S := by
  have hS := d.positive
  have hw := d.scale
  have hs := mul_pos hw hS
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  obtain ⟨h₃,h₄⟩ := turn_length 0 hs.le
  rw [hz] at h₃ h₄
  obtain ⟨_,h₆,h₇⟩ := d.preimage (y := turn (h.weight c * S) 0) (by linarith only [h₄,hs])
  exact ⟨lt_of_mul_lt_mul_left (by linarith only [h₃,h₆,hs]) hw.le,
    lt_of_mul_lt_mul_left (by linarith only [h₄,h₇,hs]) hw.le⟩

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
