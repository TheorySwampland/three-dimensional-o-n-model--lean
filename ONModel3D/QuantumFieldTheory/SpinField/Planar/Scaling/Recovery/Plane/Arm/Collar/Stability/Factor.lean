module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Stability
import Mathlib.Tactic.FieldSimp

/-! The finite left redraw fixes a table that factors on every label class. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar

open Finset
open Scaling.Equator.Contact.Outer

variable {U V I : Type} [Fintype U] [Fintype V] [DecidableEq I]

private theorem redraw_factor (a : U → I) (r : U → ℝ) (c : I → V → ℝ)
    (hr : ∀ u, 0 ≤ r u) (hc : ∀ i v, 0 ≤ c i v) (x : U × V) :
    let q (w : U × V) := r w.1 * c (a w.1) w.2
    Redraw.redrawLeft a (fun u => ∑ v, q (u,v)) q x = q x := by
  intro q
  let R := Redraw.mass a r (a x.1)
  let C := ∑ v, c (a x.1) v
  have hR : Redraw.mass a (fun u => ∑ v, q (u,v)) (a x.1) = R * C := by
    dsimp only [R, Redraw.mass]
    rw [sum_mul]
    refine sum_congr rfl fun u hu => ?_
    simp [q, Redraw.mem_fiber.mp hu, mul_sum, C]
  have hC : Redraw.mass a (fun u => q (u,x.2)) (a x.1) = R * c (a x.1) x.2 := by
    dsimp only [R, Redraw.mass]
    rw [sum_mul]
    exact sum_congr rfl fun u hu => by simp only [q, Redraw.mem_fiber.mp hu]
  simp only [Redraw.redrawLeft]
  rw [hR,hC,show (∑ v, q (x.1,v)) = r x.1 * C by simp only [q, C, mul_sum]]
  by_cases h₁ : R = 0
  · have h := Redraw.weight_eq_zero hr h₁ (rfl : a x.1 = a x.1)
    simp [h₁,h,q]
  by_cases h₂ : C = 0
  · have h := (single_le_sum (fun v _ => hc (a x.1) v) (mem_univ x.2)).trans_eq h₂
    have hz := h.antisymm (hc (a x.1) x.2)
    simp [h₂,hz,q]
  change r x.1 * C / (R*C) * (R * c (a x.1) x.2) = r x.1 * c (a x.1) x.2
  field_simp [h₁,h₂]

theorem factor_error (a : U → I) (p : U × V → ℝ) (hp : ∀ x, 0 ≤ p x)
    (r : U → ℝ) (c : I → V → ℝ) (hr : ∀ u, 0 ≤ r u) (hc : ∀ i v, 0 ≤ c i v) :
    Label.ringLeft a p ≤ 4 * ∑ x, |p x - r x.1 * c (a x.1) x.2| := by
  let q (x : U × V) := r x.1 * c (a x.1) x.2
  have hq : Label.ringLeft a q = 0 := by
    unfold Label.ringLeft
    refine sum_eq_zero fun x _ => ?_
    rw [show Redraw.redrawLeft a (fun u => ∑ v, q (u,v)) q x = q x
      from redraw_factor a r c hr hc x]
    simp
  have h := Multiply.ringLeft_stable a hp (q := q) (fun x => mul_nonneg (hr x.1) (hc _ _))
  rw [hq,sub_zero] at h
  exact (le_abs_self _).trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
end
