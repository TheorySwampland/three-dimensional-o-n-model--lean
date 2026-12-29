module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! # Finite conditional averages -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw

open Finset

variable {X K E : Type*} [Fintype X] [DecidableEq K]

def fiber (f : X → K) (k : K) : Finset X :=
  univ.filter fun x => f x = k

@[simp] theorem mem_fiber {f : X → K} {k : K} {x : X} :
    x ∈ fiber f k ↔ f x = k := by simp [fiber]

def mass (f : X → K) (w : X → ℝ) (k : K) : ℝ :=
  ∑ x ∈ fiber f k, w x

def weighted [AddCommMonoid E] [SMul ℝ E] (f : X → K) (w : X → ℝ) (g : X → E) (k : K) : E :=
  ∑ x ∈ fiber f k, w x • g x

def mean [AddCommMonoid E] [SMul ℝ E] (f : X → K) (w : X → ℝ) (g : X → E) (k : K) : E :=
  (mass f w k)⁻¹ • weighted f w g k

theorem mass_nonneg (f : X → K) {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (k : K) :
    0 ≤ mass f w k :=
  sum_nonneg fun x _ => hw x

theorem weight_eq_zero {f : X → K} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) {k : K}
    (hk : mass f w k = 0) {x : X} (hx : f x = k) : w x = 0 := by
  classical
  exact (single_le_sum (fun y _ => hw y) (mem_fiber.mpr hx)).trans_eq hk |>.antisymm (hw x)

theorem mass_smul_mean [AddCommMonoid E] [Module ℝ E]
    {f : X → K} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (g : X → E) (k : K) :
    mass f w k • mean f w g k = weighted f w g k := by
  by_cases hk : mass f w k = 0
  · rw [hk, zero_smul, weighted]
    symm
    exact sum_eq_zero fun x hx => by rw [weight_eq_zero hw hk (mem_fiber.mp hx), zero_smul]
  rw [mean, smul_smul, mul_inv_cancel₀ hk, one_smul]

theorem mean_center {f : X → K} {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (g : X → ℝ) (a : ℝ) (k : K) :
    mass f w k * |mean f w g k - a| ≤ ∑ x ∈ fiber f k, w x * |g x - a| := by
  rw [← abs_of_nonneg (mass_nonneg f hw k), ← abs_mul]
  have hm := mass_smul_mean hw g k (f := f)
  simp only [smul_eq_mul, weighted] at hm
  rw [mul_sub, hm, show mass f w k * a = ∑ x ∈ fiber f k, w x * a by rw [mass, sum_mul],
    ← sum_sub_distrib]
  simp only [← mul_sub]
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  exact sum_congr rfl fun x _ => by rw [abs_mul, abs_of_nonneg (hw x)]

theorem mean_error [Fintype K] {f : X → K} {w : X → ℝ}
    (hw : ∀ x, 0 ≤ w x) (g : X → ℝ) (a : K → ℝ) :
    (∑ x, w x * |g x - mean f w g (f x)|) ≤ 2 * ∑ x, w x * |g x - a (f x)| := by
  rw [← Finset.sum_fiberwise Finset.univ f (fun x => w x * |g x - mean f w g (f x)|),
    ← Finset.sum_fiberwise Finset.univ f (fun x => w x * |g x - a (f x)|), mul_sum]
  apply sum_le_sum
  intro k _
  change (∑ x ∈ fiber f k, w x * |g x - mean f w g (f x)|) ≤
    2 * ∑ x ∈ fiber f k, w x * |g x - a (f x)|
  have h (x : X) (hx : x ∈ fiber f k) := mem_fiber.mp hx
  have ht : (∑ x ∈ fiber f k, w x * |g x - a (f x)|) =
      ∑ x ∈ fiber f k, w x * |g x - a k| :=
    sum_congr rfl fun x hx => by rw [h x hx]
  rw [ht]
  calc
    _ ≤ ∑ x ∈ fiber f k, w x * (|g x - a k| + |mean f w g k - a k|) := by
      apply sum_le_sum
      intro x hx
      rw [h x hx]
      refine mul_le_mul_of_nonneg_left ?_ (hw x)
      have ht := abs_sub_le (g x) (a k) (mean f w g k)
      rwa [abs_sub_comm (a k) (mean f w g k)] at ht
    _ = (∑ x ∈ fiber f k, w x * |g x - a k|) + mass f w k * |mean f w g k - a k| := by
      simp only [mul_add, sum_add_distrib, mass, sum_mul]
    _ ≤ _ := by
      rw [two_mul]
      exact add_le_add le_rfl (mean_center hw g (a k) k)

theorem mass_prod {Y L : Type*} [Fintype Y] [DecidableEq L] (f : X → K) (g : Y → L)
    (w : X → ℝ) (v : Y → ℝ) (k : K × L) :
    mass (Prod.map f g) (fun (x,y) => w x * v y) k = mass f w k.1 * mass g v k.2 := by
  unfold mass
  have hf : fiber (Prod.map f g) k = (fiber f k.1) ×ˢ (fiber g k.2) := by
    ext p
    simp only [mem_fiber, Finset.mem_product, Prod.ext_iff]
    rfl
  rw [hf, Finset.sum_product, sum_mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Redraw
end
