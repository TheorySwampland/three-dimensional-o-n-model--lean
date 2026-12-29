module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant

/-! Inversions followed by similarities, their local dilation factors,
inverses and compositions. The case of a composition which is a
similarity is excluded by a condition on the poles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Matrix
open Stress (Tensor)
open Stress.Geometry (radius_pos radius_smul radius_mulVec radius_neg reflection_orthogonal)
open Current.SpinOne (inversion_twice inversion_similar inversion_sub inversion_radius
  inversion_nonzero inversion_neg)

/-- An inversion followed by a similarity. -/
structure Motion where
  base : Point 2
  pole : Point 2
  scale : ℝ
  pos : 0 < scale
  frame : Tensor
  orth : frame.transpose * frame = 1

namespace Motion

variable (h k : Motion) {x y : Point 2}

def map (x : Point 2) : Point 2 := h.base + h.scale • h.frame *ᵥ inversion (x - h.pole)

/-- The square of the local dilation factor is the product of two weights
in the formula for distances. -/
def weight (x : Point 2) : ℝ := h.scale / radius (x - h.pole)^2

variable {h k}

theorem offset (hx : x ≠ h.pole) : 0 < radius (x - h.pole) := radius_pos (sub_ne_zero.mpr hx)

theorem weight_pos (hx : x ≠ h.pole) : 0 < h.weight x := div_pos h.pos (pow_pos (offset hx) 2)

theorem distance (hx : x ≠ h.pole) (hy : y ≠ h.pole) :
    radius (h.map x - h.map y)^2 = h.weight x * h.weight y * radius (x - y)^2 := by
  have he : h.map x - h.map y =
      h.scale • h.frame *ᵥ (inversion (x - h.pole) - inversion (y - h.pole)) := by
    unfold map
    rw [add_sub_add_left_eq_sub,← smul_sub,← mulVec_sub]
  rw [he,radius_smul h.pos.le,radius_mulVec h.orth,
    inversion_radius (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy),sub_sub_sub_cancel_right]
  have h₁ := (offset hx).ne'
  have h₂ := (offset hy).ne'
  unfold weight
  field_simp

theorem map_offset (hx : x ≠ h.pole) :
    radius (h.map x - h.base) = h.scale / radius (x - h.pole) := by
  have he : h.map x - h.base = h.scale • h.frame *ᵥ inversion (x - h.pole) :=
    add_sub_cancel_left _ _
  rw [he,radius_smul h.pos.le,radius_mulVec h.orth,
    Stress.Insertion.Radial.inv_radius (sub_ne_zero.mpr hx),div_eq_mul_inv]

theorem map_ne (hx : x ≠ h.pole) : h.map x ≠ h.base := by
  intro he
  have ht := map_offset hx
  rw [he,sub_self] at ht
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  rw [hz] at ht
  exact (div_pos h.pos (offset hx)).ne ht

theorem injective (hx : x ≠ h.pole) (hy : y ≠ h.pole) (he : h.map x = h.map y) : x = y := by
  by_contra hn
  have ht := distance hx hy
  rw [he,sub_self] at ht
  have hz : radius (0 : Point 2) = 0 := by simp [radius]
  rw [hz] at ht
  have := mul_pos (mul_pos (weight_pos hx) (weight_pos hy))
    (pow_pos (radius_pos (sub_ne_zero.mpr hn)) 2)
  exact this.ne ((zero_pow two_ne_zero).symm.trans ht)

theorem frame_right (h : Motion) : h.frame * h.frame.transpose = 1 := mul_eq_one_comm.mp h.orth

variable (h) in
def inverse : Motion where
  base := h.pole
  pole := h.base
  scale := h.scale
  pos := h.pos
  frame := h.frame.transpose
  orth := by rw [transpose_transpose]; exact h.frame_right

theorem inverse_map (_hx : x ≠ h.pole) : h.inverse.map (h.map x) = x := by
  have hs := h.pos.ne'
  have he : h.map x - h.base = h.scale • h.frame *ᵥ inversion (x - h.pole) :=
    add_sub_cancel_left _ _
  change h.pole + h.scale • h.frame.transpose *ᵥ inversion (h.map x - h.base) = x
  rw [he,inversion_similar h.orth h.pos,inversion_twice,mulVec_smul,mulVec_mulVec,h.orth,
    one_mulVec,smul_inv_smul₀ hs,add_sub_cancel]

theorem inverse_weight (hx : x ≠ h.pole) : h.inverse.weight (h.map x) * h.weight x = 1 := by
  have h₁ := (offset hx).ne'
  have hs := h.pos.ne'
  change h.scale / radius (h.map x - h.base)^2 * (h.scale / radius (x - h.pole)^2) = 1
  rw [map_offset hx]
  field_simp

/-- Follow a motion by an isometry. -/
def carry (h : Motion) (O : Tensor) (hO : O.transpose * O = 1) (v : Point 2) : Motion where
  base := O *ᵥ h.base + v
  pole := h.pole
  scale := h.scale
  pos := h.pos
  frame := O * h.frame
  orth := by rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc O.transpose,hO,Matrix.one_mul,h.orth]

theorem carry_map (O : Tensor) (hO : O.transpose * O = 1) (v x : Point 2) :
    (h.carry O hO v).map x = O *ᵥ h.map x + v := by
  unfold map carry
  rw [mulVec_add,mulVec_smul,mulVec_mulVec,add_right_comm]

theorem carry_weight (O : Tensor) (hO : O.transpose * O = 1) (v x : Point 2) :
    (h.carry O hO v).weight x = h.weight x := rfl

/-- The offset of the pole of a composition from the first pole. -/
def shift (k h : Motion) : Point 2 :=
  -inversion (h.scale⁻¹ • h.frame.transpose *ᵥ (h.base - k.pole))

theorem shift_ne (hk : k.pole ≠ h.base) : shift k h ≠ 0 := by
  refine neg_ne_zero.mpr (inversion_nonzero (smul_ne_zero (inv_ne_zero h.pos.ne') ?_))
  intro he
  have ht := congrArg (h.frame *ᵥ ·) he
  simp only [mulVec_mulVec,h.frame_right,one_mulVec,mulVec_zero] at ht
  exact hk (sub_eq_zero.mp ht).symm

def comp (k h : Motion) (hk : k.pole ≠ h.base) : Motion where
  base := k.base - (k.scale / h.scale) • (k.frame * h.frame) *ᵥ shift k h
  pole := h.pole + shift k h
  scale := k.scale * radius (shift k h)^2 / h.scale
  pos := div_pos (mul_pos k.pos (pow_pos (radius_pos (shift_ne hk)) 2)) h.pos
  frame := k.frame * h.frame * reflection (shift k h)
  orth := by
    have h₁ := k.orth
    have h₂ := h.orth
    have h₃ := reflection_orthogonal (shift_ne hk)
    simp only [transpose_mul]
    calc
      _ = (reflection (shift k h)).transpose * (h.frame.transpose *
          ((k.frame.transpose * k.frame) * h.frame)) * reflection (shift k h) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by
        rw [h₁,Matrix.one_mul,h₂,Matrix.mul_one]
        exact h₃

private theorem relative (h k : Motion) (x : Point 2) :
    h.map x - k.pole = h.scale • h.frame *ᵥ
      (inversion (x - h.pole) - inversion (shift k h)) := by
  have hs := h.pos.ne'
  rw [shift,inversion_neg,inversion_twice,sub_neg_eq_add,mulVec_add,smul_add,mulVec_smul,
    smul_inv_smul₀ hs,mulVec_mulVec,h.frame_right,one_mulVec]
  unfold map
  abel

theorem comp_apart (hk : k.pole ≠ h.base) (hm : h.map x ≠ k.pole) :
    x ≠ (comp k h hk).pole := by
  intro he
  apply hm
  have hu : x - h.pole = shift k h := by rw [he]; exact add_sub_cancel_left _ _
  have ht := relative h k x
  rw [hu,sub_self,mulVec_zero,smul_zero] at ht
  exact sub_eq_zero.mp ht

theorem comp_map (hx : x ≠ h.pole) (hk : k.pole ≠ h.base) (hm : h.map x ≠ k.pole) :
    (comp k h hk).map x = k.map (h.map x) := by
  have hq := shift_ne hk
  have hu := sub_ne_zero.mpr hx
  have hne : shift k h ≠ x - h.pole := fun he => comp_apart hk hm
    (show x = h.pole + shift k h by rw [he,add_sub_cancel])
  have hs := h.pos.ne'
  have hr := (radius_pos hq).ne'
  symm
  unfold map
  rw [show h.base + h.scale • h.frame *ᵥ inversion (x - h.pole) = h.map x from rfl,
    relative h k x,inversion_similar h.orth h.pos,inversion_sub hq hu hne]
  change _ = k.base - (k.scale / h.scale) • (k.frame * h.frame) *ᵥ shift k h +
    (k.scale * radius (shift k h)^2 / h.scale) • (k.frame * h.frame * reflection (shift k h)) *ᵥ
      inversion (x - (h.pole + shift k h))
  rw [← sub_sub x,mulVec_smul,mulVec_mulVec,mulVec_sub,mulVec_smul,mulVec_mulVec,smul_sub,
    smul_sub,smul_smul,smul_smul,smul_smul]
  rw [show k.scale * h.scale⁻¹ * radius (shift k h)^2 =
    k.scale * radius (shift k h)^2 / h.scale by ring,← div_eq_mul_inv]
  abel

theorem comp_weight (hx : x ≠ h.pole) (hk : k.pole ≠ h.base) (hm : h.map x ≠ k.pole) :
    (comp k h hk).weight x = k.weight (h.map x) * h.weight x := by
  have hq := shift_ne hk
  have hu := sub_ne_zero.mpr hx
  have hs := h.pos.ne'
  have h₁ := (radius_pos hq).ne'
  have h₂ := (radius_pos hu).ne'
  have h₃ := (offset (comp_apart hk hm)).ne'
  have he : radius (h.map x - k.pole) = h.scale *
      (radius (x - (comp k h hk).pole) / (radius (x - h.pole) * radius (shift k h))) := by
    rw [relative h k x,radius_smul h.pos.le,radius_mulVec h.orth,inversion_radius hu hq,
      sub_sub]
    rfl
  unfold weight
  rw [he]
  change k.scale * radius (shift k h)^2 / h.scale / _ = _
  field_simp

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
