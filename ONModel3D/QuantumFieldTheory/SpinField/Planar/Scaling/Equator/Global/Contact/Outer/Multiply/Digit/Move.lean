module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Stability
import Mathlib.Tactic.Linarith

/-! A uniform ratio bound on the high digits controls the price of
moving them to the exterior, independently of the register sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Digit

open Label

variable {Q H K Y I : Type} [Fintype Q] [Fintype H] [Fintype K] [Fintype Y]
    [Nonempty H] [Nonempty K] [DecidableEq K] [DecidableEq I]

private theorem abs_sub_ratio {p q r : ℝ}
    (hr : 1 ≤ r) (h₁ : p ≤ r * q) (h₂ : q ≤ r * p) :
    |p - q| ≤ (r - 1) * p := by
  rcases le_total p q with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),sub_mul,one_mul]
    linarith only [h₂]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (show p - q ≤ (r-1) * q from ?_).trans (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr))
    rw [sub_mul,one_mul]
    exact sub_le_sub h₁ le_rfl

theorem move_high (v : Q → I) {p : (Q × (H × K)) × Y → ℝ}
    (hp : ∀ z, 0 ≤ p z) (hs : ∑ z, p z = 1) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ x y u w, p ((x,u),y) ≤ r * p ((x,w),y)) :
    ringLeft v (fun z : Q × (H × K) × Y => p ((z.1,z.2.1),z.2.2)) ≤
      ringLeft (fun z => (v z.1,z.2.2)) p + 8 * (r - 1) := by
  let b : H × K := Classical.choice inferInstance
  let q (z : Q × Y) := p ((z.1,b),z.2)
  let q₁ (z : (Q × (H × K)) × Y) := q (z.1.1,z.2)
  let e := (Equiv.prodAssoc Q (H × K) Y).symm
  let a (z : Q × (H × K)) := (v z.1,z.2.2)
  have hh : (∑ z, |p z - q₁ z|) ≤ r - 1 := by
    calc
      _ ≤ ∑ z, (r - 1) * p z := by
        refine Finset.sum_le_sum fun ⟨⟨x,u⟩,y⟩ _ => ?_
        exact abs_sub_ratio hr (h x y u b) (h x y b u)
      _ = r - 1 := by rw [← Finset.mul_sum,hs,mul_one]
  have hl := ringLeft_stable a hp (show ∀ z, 0 ≤ q₁ z from fun _ => hp _)
  have hf := ringLeft_stable v (show ∀ z, 0 ≤ p (e z) from fun _ => hp _)
    (show ∀ z, 0 ≤ q₁ (e z) from fun _ => hp _)
  have he : ringLeft a q₁ = ringLeft v (fun z => q₁ (e z)) :=
    ringLeft_uniform_high (H := H) (K := K) v q
  rw [e.sum_comp (fun z => |p z - q₁ z|)] at hf
  change ringLeft v (fun z => p (e z)) ≤ ringLeft a p + _
  linarith only [(abs_le.mp hl).1,(abs_le.mp hf).2,hh,he]

end Digit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
