module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Price

/-! Three concentric exit radii and a single sampling scale.
The first two radii are for the marked endpoints. The last is
covered by cubes on which both endpoint changes are made. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Critical (mem_box_norm)

structure Size (B L U i r s R t : ℕ) : Prop where
  width : t = (L+8)*2^i
  inner : 4*(2^i + (B+1)*2^i) ≤ r
  gap : 2*r ≤ s
  room : 8*s ≤ R
  wide : 4*(t+10*t) ≤ R
  cap : 2*R ≤ U*2^i

variable {B L U s R : ℕ}

theorem size (B L i : ℕ) :
    let d := 4*(B+L+10)
    Size B L (32*d) i (d*2^i) (2*(d*2^i)) (16*(d*2^i)) ((L+8)*2^i) := by
  dsimp only
  constructor
  · rfl
  · nth_rw 1 [← Nat.one_mul (2^i)]
    rw [← Nat.add_mul,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact le_rfl
  · omega
  · rw [← Nat.mul_assoc 10,← Nat.add_mul,← Nat.mul_assoc,← Nat.mul_assoc 16]
    exact Nat.mul_le_mul_right _ (by omega)
  · simp only [← Nat.mul_assoc]
    exact le_rfl

namespace Size

theorem basic (h : Size B L U i r s R t) :
    1 ≤ U ∧ 1 ≤ t ∧ 2*t ≤ R ∧ 4*2^i ≤ r ∧ r ≤ s ∧ 8*s ≤ R := by
  have h₀ := one_le_pow₀ (show 1 ≤ (2:ℕ) by decide) (n := i)
  have h₁ := h.inner
  have h₂ := h.gap
  have h₃ := h.room
  have h₄ := h.wide
  have h₅ : 1 ≤ t := (show 1 ≤ (L+8)*2^i from Nat.mul_pos (by omega) h₀).trans h.width.ge
  have h₆ : 1 ≤ U := by
    have := h.cap
    by_contra hn
    rw [show U = 0 by omega,zero_mul] at this
    omega
  exact ⟨h₆,h₅,by omega,by omega,by omega,h₃⟩

theorem target (h : Size B L U i r s R t) (hs : Shell o z R t (10*t)) :
    ∀ w : ↥(box N), cube z t w → outside o s w := by
  intro w hw
  have hd := mem_box_norm.mp hw
  have he := (hs.ring (show dist w.val z ≤ ↑(10*t:ℕ) by
    rw [dist_eq_norm]; exact hd.trans (Nat.cast_le.mpr (by omega)))).1
  have hr : 2*(s:ℝ) ≤ R := by exact_mod_cast (show 2*s ≤ R by have := h.room; omega)
  change (s:ℝ) ≤ _
  linarith only [hr,he]

theorem samples (h : Size B L U i r s R t) (hs : Shell o z R t (10*t))
    (hr : Room N o R) (ha : 4*(R:ℝ) ≤ dist a.val o) :
    ∀ w ∈ box (3*t), 2*(s:ℝ) ≤ dist (place N z w).val o ∧
      (2:ℝ)^i < dist (place N z w).val a.val := by
  intro w hw
  have hd (v : Site) (hv : v ∈ box (3*t)) : dist (z+v) z ≤ ((10*t:ℕ):ℝ) := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (mem_box_norm.mp hv).trans (Nat.cast_le.mpr (by omega))
  rw [place_eq (fun v hv => hr _ (hs.ring (hd v hv)).2) w hw]
  obtain ⟨h₁,h₂⟩ := hs.ring (hd w hw)
  have h₃ : 8*(s:ℝ) ≤ R := by exact_mod_cast h.room
  have h₄ : 4*(2:ℝ)^i ≤ s := by
    obtain ⟨_,_,_,hi,hr',_⟩ := h.basic
    exact_mod_cast hi.trans hr'
  constructor
  · linarith only [h₁,h₃]
  · linarith only [ha,h₂,h₃,h₄,dist_triangle_left a.val o (z+w),
      (show 0 < (2:ℝ)^i by positivity)]

end Size

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
