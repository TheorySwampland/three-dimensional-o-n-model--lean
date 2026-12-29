module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Crossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The composition of a centered motion, a reflection, the inverse motion
and the motion of a sphere is again one centered motion with a far
pole. Its image lies below a plane at a large relative height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation QFTInfra.CFT Metric Matrix
open Stress (Tensor)
open Stress.Geometry (radius_pos radius_smul radius_neg radius_mulVec)
open Current.SpinOne (inversion_similar inversion_neg)

namespace Crossing

variable {h : Motion} {c x y : Point 2} {r S : ℝ} (d : Crossing h c r S)

include d

/-- The whole composition is one centered motion with a far pole. Its
image lies below a horizontal plane at a height much larger than its
size. -/
theorem compose : ∃ (g : Motion) (v : Point 2), g.map c = 0 ∧ Far g c r 1024 ∧
    (∀ x, radius (x - c) ≤ S/2 →
      let f := face c (S/2) (-1) (half_pos d.positive)
      let y := h.inverse.map (turn (h.weight c * S) (h.map x))
      y ≠ f.pole ∧ g.map x = f.map y + v ∧
        g.weight x = f.weight y * (h.inverse.weight (turn (h.weight c * S) (h.map x)) * h.weight x)) ∧
    16 * (g.weight c * r) < (-1)*(S/2)/2 + v 2 := by
  have hS := d.positive
  have hw := d.scale
  have hs := mul_pos hw hS
  have hσ : (-1:ℝ)^2 = 1 := by norm_num
  let s := h.weight c * S
  let f := face c (S/2) (-1) (half_pos hS)
  let A := h.carry flip flip_orth (Pi.single 2 (2*s))
  have hA (x : Point 2) : A.map x = turn s (h.map x) :=
    (Motion.carry_map _ _ _ _).trans (turn_eq _ _).symm
  have hf : radius (f.pole - c) = S/2 := face_pole (half_pos hS) hσ
  have hfp := d.point (x := f.pole) (by rw [hf]; linarith only [hS])
  have hk₁ : f.pole ≠ h.inverse.base := hfp.1
  let k := f.comp h.inverse hk₁
  have hkp : k.pole = h.map f.pole := by
    refine (Motion.comp_pole hk₁).trans ?_
    rw [Motion.inverse_inverse]
  have hbig : 64 * s ≤ radius h.base := by
    rw [Motion.base_length d.ne d.center,radius_comm]
    have := mul_le_mul_of_nonneg_left d.high hw.le
    linarith only [this]
  have hAb : A.base = turn s h.base := (turn_eq s h.base).symm
  have hk₂ : k.pole ≠ A.base := by
    intro he
    have h₁ := (turn_length h.base hs.le).1
    have h₂ : radius (turn s h.base) = radius (turn s h.base - 0) := by rw [sub_zero]
    have h₃ : radius h.base ≤ 2*s + radius (turn s h.base) := by
      have := (turn_length (turn s h.base) hs.le).2
      rwa [turn_twice] at this
    rw [← hAb,← he,hkp] at h₃
    have h₄ := hfp.2
    rw [hf] at h₄
    linarith only [h₃,h₄,hbig,hs]
  let g₀ := k.comp A hk₂
  let v := -g₀.map c
  have hgp : g₀.pole = h.inverse.map (turn s (h.map f.pole)) := by
    have hAp : A.inverse.map k.pole = h.inverse.map (turn s k.pole) := by
      have hky : k.pole ≠ A.base := hk₂
      have ht : turn s k.pole ≠ h.base := fun he => hk₂ (by rw [hAb,← he,turn_twice])
      let z := h.inverse.map (turn s k.pole)
      have hz : z ≠ h.pole := Motion.map_ne (h := h.inverse) ht
      have hhz : h.map z = turn s k.pole := by
        have := Motion.inverse_map (h := h.inverse) ht
        rwa [Motion.inverse_inverse] at this
      have hAz : A.map z = k.pole := by rw [hA,hhz,turn_twice]
      have := Motion.inverse_map (h := A) (x := z) hz
      rwa [hAz] at this
    exact (Motion.comp_pole hk₂).trans (hAp.trans (by rw [hkp]))
  let g := g₀.carry 1 (by simp) v
  have hg (x : Point 2) : g.map x = g₀.map x + v :=
    (Motion.carry_map _ _ _ _).trans (by rw [one_mulVec])
  have hform (x : Point 2) (hx : radius (x - c) ≤ S/2) :
      h.inverse.map (turn s (h.map x)) ≠ f.pole ∧
        g.map x = f.map (h.inverse.map (turn s (h.map x))) + v ∧
        g.weight x = f.weight (h.inverse.map (turn s (h.map x))) *
          (h.inverse.weight (turn s (h.map x)) * h.weight x) := by
    obtain ⟨h₁,h₂⟩ := d.outside hx
    have h₃ : h.inverse.map (turn s (h.map x)) ≠ f.pole := by
      intro he
      rw [he,hf] at h₂
      linarith only [h₂,hS]
    have h₄ : x ≠ A.pole := (d.point (hx.trans (half_le_self hS.le))).1
    have h₅ : A.map x ≠ k.pole := by
      intro he
      rw [hA,hkp] at he
      apply h₃
      rw [he,Motion.inverse_map hfp.1]
    have h₆ : A.map x ≠ h.inverse.pole := by rw [hA]; exact h₁
    have h₇ : h.inverse.map (A.map x) ≠ f.pole := by rw [hA]; exact h₃
    refine ⟨h₃,?_,?_⟩
    · rw [hg,Motion.comp_map h₄ hk₂ h₅,Motion.comp_map h₆ hk₁ h₇,hA]
    · change g₀.weight x = _
      rw [Motion.comp_weight h₄ hk₂ h₅,Motion.comp_weight h₆ hk₁ h₇,hA,mul_assoc]
      rfl
  have hcc : radius (c - c) ≤ S/2 := by
    rw [sub_self]
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    linarith only [hz,hS]
  refine ⟨g,v,?_,⟨d.size,by norm_num,?_⟩,hform,?_⟩
  · rw [hg]
    exact add_neg_cancel _
  · have h₁ := (d.outside (x := f.pole) hf.le).2
    change _ ≤ radius (g₀.pole - c)
    rw [hgp]
    linarith only [h₁,d.low,hS]
  obtain ⟨h₁,h₂,h₃⟩ := hform c hcc
  rw [d.center] at h₁ h₂ h₃
  obtain ⟨h₄,h₅⟩ := d.outside_center
  let Y := turn s 0
  let y := h.inverse.map Y
  have hY : radius Y = 2*s := by
    have hz : radius (0 : Point 2) = 0 := by simp [radius]
    obtain ⟨h₆,h₇⟩ := turn_length 0 hs.le
    rw [hz] at h₆ h₇
    exact le_antisymm (by linarith only [h₇]) (by linarith only [h₆])
  have hYb : Y ≠ h.base := by
    have := (d.outside hcc).1
    rwa [d.center] at this
  have hv : v 2 = -(f.map y 2) := by
    have h₆ : g₀.map c = f.map y := by
      have := h₂
      rw [hg] at this
      exact add_right_cancel this
    change (-g₀.map c) 2 = _
    rw [h₆]
    rfl
  have hheight := face_height (c := c) (x := y) (half_pos hS) hσ h₁
  have hD := pow_pos (Motion.offset (h := f) h₁) 2
  have hwf : f.weight y = (S/2)^2 / radius (y - f.pole)^2 := rfl
  have hinv : h.inverse.weight Y * h.weight c ≤ 2 := by
    have hb : h.map c ≠ h.inverse.pole := Motion.map_ne d.ne
    have h₆ := Motion.distance (h := h.inverse) (x := Y) (y := h.map c) hYb hb
    have h₇ := Motion.inverse_weight d.ne
    rw [Motion.inverse_map d.ne,d.center,sub_zero,hY] at h₆
    rw [d.center] at h₇
    have h₈ : h.inverse.weight Y * h.weight c * (4*S^2) = radius (y - c)^2 := by
      rw [h₆]
      change _ = h.inverse.weight Y * h.inverse.weight 0 * (2*(h.weight c * S))^2
      linear_combination (-(4 * h.inverse.weight Y * h.weight c * S^2)) * h₇
    have h₉ := pow_lt_pow_left₀ h₅ (radius_nonneg _) two_ne_zero
    refine le_of_mul_le_mul_right ?_ (show 0 < 4*S^2 by positivity)
    rw [h₈]
    change radius (y - c)^2 < _ at h₉
    nlinarith only [h₉,hS]
  rw [h₃,hv]
  change 16 * (f.weight y * (h.inverse.weight Y * h.weight c) * r) < _
  have hr := d.size
  have hwpos : 0 ≤ f.weight y := (Motion.weight_pos h₁).le
  have h₆ : 16 * (f.weight y * (h.inverse.weight Y * h.weight c) * r) ≤
      16 * (f.weight y * 2 * r) := by gcongr
  refine h₆.trans_lt ?_
  refine lt_of_mul_lt_mul_left ?_ (mul_pos two_pos hD).le
  have h₇ : 2 * radius (y - f.pole)^2 * (16 * (f.weight y * 2 * r)) = 16*S^2*r := by
    have hD' : radius (y - f.pole) ≠ 0 := (Motion.offset (h := f) h₁).ne'
    rw [hwf]
    field_simp
  have h₈ : 2 * radius (y - f.pole)^2 * (-1*(S/2)/2 + -(f.map y 2)) =
      S/2 * (radius (y - c)^2 - (S/2)^2) := by
    linear_combination -hheight
  rw [h₇,h₈]
  have h₉ := pow_lt_pow_left₀ h₄ (by positivity) two_ne_zero
  change _ < radius (y - c)^2 at h₉
  have h₁₀ : 16*S^2*r ≤ S/2*(32*S*r) := by linarith only [show 16*S^2*r = S/2*(32*S*r) by ring]
  refine h₁₀.trans_lt (mul_lt_mul_of_pos_left ?_ (half_pos hS))
  nlinarith only [h₉,mul_le_mul_of_nonneg_left d.low hS.le,hS]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
