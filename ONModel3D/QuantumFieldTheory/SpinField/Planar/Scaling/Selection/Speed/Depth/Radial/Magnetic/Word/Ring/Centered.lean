module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Switch

/-! Under the measured two-copy exchange, a centered function of
the inner data has small pairing against any bounded function on
the outer side. Both may read the full common record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open WordJet.Shield
open Finset
open scoped Classical

variable {B U V : Type} [Fintype B] [Fintype U] [Fintype V]
    {p : B × U × V → ℝ} {T δ : ℝ} {u : B → U → ℝ} {v : B → V → ℝ}

theorem exchange_zero
    (hu : ∀ g : B → ℝ, ∑ x, p x * (u x.1 x.2.1 * g x.1) = 0)
    (v : B → V → ℝ) :
    total univ p Prod.fst (fun x y => u x.1 y.2.1 * v x.1 x.2.2) = 0 := by
  refine sum_eq_zero fun x _ => ?_
  let g := fun b : B => if b = x.1 then v x.1 x.2.2 else 0
  have he := congrArg (fun z => p x * (mass univ p Prod.fst x)⁻¹ * z) (hu g)
  rw [mul_zero,mul_sum] at he
  refine Eq.trans (sum_congr rfl fun y _ => ?_) he
  simp only [twin,kernel,g]
  split
  · rename_i h
    rw [h]
    ring
  ring

theorem exchange_centered (hp : ∀ x, 0 ≤ p x)
    (h : mix univ p Prod.fst swap δ) (ht : 0 ≤ T)
    (hu : ∀ b a, |u b a| ≤ T) (hv : ∀ b a, |v b a| ≤ 1)
    (hc : ∀ g : B → ℝ, ∑ x, p x * (u x.1 x.2.1 * g x.1) = 0) :
    |∑ x, p x * (u x.1 x.2.1 * v x.1 x.2.2)| ≤ T * δ := by
  let G := fun x : B × U × V => u x.1 x.2.1 * v x.1 x.2.2
  have hb (x) : |G x| ≤ T := by
    rw [show G x = u x.1 x.2.1 * v x.1 x.2.2 from rfl,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv ..)).trans (hu ..)
  have he := h T ht (fun x _ => G x) (fun x _ => hb x)
  have h₀ : total univ p Prod.fst (fun x y => G (swap x y)) = 0 := exchange_zero hc v
  rw [h₀,sub_zero,total,twin_left (fun x _ => hp x)] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
