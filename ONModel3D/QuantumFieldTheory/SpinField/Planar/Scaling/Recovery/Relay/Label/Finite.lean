module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Redraw.Density

/-! On a finite table the one-sided test bound controls the full
absolute sum of the error after redrawing from the labelled marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset
open Scaling.Equator.Contact.Outer.Redraw (fiber mass mean weighted redrawLeft redrawRight mem_fiber)

variable {U V K Z : Type} [Fintype U] [Fintype V] [Fintype K] [DecidableEq K]
    {d : ℝ}

private theorem weighted_swap (a : U → K) (u p f : U → ℝ) :
    (∑ x, ((u x / mass a u (a x)) * mass a p (a x)) * f x) =
      ∑ x, p x * mean a u f (a x) := by
  rw [← Finset.sum_fiberwise Finset.univ a
    (fun x => ((u x / mass a u (a x)) * mass a p (a x)) * f x),
    ← Finset.sum_fiberwise Finset.univ a (fun x => p x * mean a u f (a x))]
  apply sum_congr rfl
  intro k _
  change (∑ x ∈ fiber a k, ((u x / mass a u (a x)) * mass a p (a x)) * f x) =
    ∑ x ∈ fiber a k, p x * mean a u f (a x)
  calc
    _ = ∑ x ∈ fiber a k, ((mass a u k)⁻¹ * mass a p k) * (u x * f x) :=
      sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]; ring
    _ = mass a p k * mean a u f k := by
      rw [← mul_sum,mean,weighted]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      rw [mass,sum_mul]
      exact sum_congr rfl fun x hx => by rw [mem_fiber.mp hx]

theorem left_dual (a : U → K) (u : U → ℝ) (p f : U × V → ℝ) :
    (∑ x, redrawLeft a u p x * f x) =
      ∑ x, p x * mean a u (fun x' => f (x',x.2)) (a x.1) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (s := (univ : Finset U))]
  exact sum_congr rfl fun y _ => weighted_swap a u (fun x => p (x,y)) (fun x => f (x,y))

private theorem sum_abs_of_tests {A : Type*} [Fintype A] (D : A → ℝ)
    (h : ∀ f : A → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → |∑ x, D x * f x| ≤ d) :
    (∑ x, |D x|) ≤ 2*d := by
  let plusTest (x : A) : ℝ := if 0 ≤ D x then 1 else 0
  let minusTest (x : A) : ℝ := if 0 ≤ D x then 0 else 1
  have hp := h plusTest (fun x => by by_cases h : 0 ≤ D x <;> simp [plusTest,h])
  have hn := h minusTest (fun x => by by_cases h : 0 ≤ D x <;> simp [minusTest,h])
  calc
    _ = ∑ x, (D x * plusTest x - D x * minusTest x) := by
      exact sum_congr rfl fun x _ => by
        by_cases h : 0 ≤ D x
        · simp [plusTest,minusTest,h,abs_of_nonneg h]
        · simp [plusTest,minusTest,h,abs_of_neg (lt_of_not_ge h)]
    _ ≤ 2*d := by
      rw [sum_sub_distrib]
      linarith only [(abs_le.mp hp).2,(abs_le.mp hn).1]

theorem left_tv (a : U → K) (u : U → ℝ) (p : U × V → ℝ)
    (h : ∀ f : U × V → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |∑ x, p x * (f x - mean a u (fun x' => f (x',x.2)) (a x.1))| ≤ d) :
    (∑ x, |p x - redrawLeft a u p x|) ≤ 2*d := by
  apply sum_abs_of_tests
  intro f hf
  simp only [sub_mul,sum_sub_distrib]
  rw [left_dual]
  simpa only [mul_sub,sum_sub_distrib] using h f hf

theorem right_dual (b : V → K) (v : V → ℝ) (p f : U × V → ℝ) :
    (∑ x, redrawRight b v p x * f x) =
      ∑ x, p x * mean b v (fun y' => f (x.1,y')) (b x.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => weighted_swap b v (fun y => p (x,y)) (fun y => f (x,y))

theorem right_tv (b : V → K) (v : V → ℝ) (p : U × V → ℝ)
    (h : ∀ f : U × V → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      |∑ x, p x * (f x - mean b v (fun y' => f (x.1,y')) (b x.2))| ≤ d) :
    (∑ x, |p x - redrawRight b v p x|) ≤ 2*d := by
  apply sum_abs_of_tests
  intro f hf
  simp only [sub_mul,sum_sub_distrib]
  rw [right_dual]
  simpa only [mul_sub,sum_sub_distrib] using h f hf

theorem matrix_left_tv [Fintype Z] (a : U → K) (u : U → ℝ) (p : Matrix (U × V) Z ℝ)
    (h : ∀ f : Matrix (U × V) Z ℝ, (∀ x z, 0 ≤ f x z ∧ f x z ≤ 1) →
      |∑ z, ∑ x, p x z * (f x z - mean a u (fun x' => f (x',x.2) z) (a x.1))| ≤ d) :
    (∑ z, ∑ x, |p x z - redrawLeft a u (p.col z) x|) ≤ 2*d := by
  have ht := sum_abs_of_tests
    (fun y : Z × (U × V) => p y.2 y.1 - redrawLeft a u (p.col y.1) y.2) (d := d) (by
      intro g hg
      rw [Fintype.sum_prod_type]
      simp only [sub_mul,sum_sub_distrib]
      simp_rw [left_dual]
      simpa only [mul_sub,sum_sub_distrib,Matrix.col,Matrix.transpose_apply] using h (fun x z => g (z,x)) (fun x z => hg (z,x)))
  simpa only [Fintype.sum_prod_type] using ht

theorem matrix_right_tv [Fintype Z] (b : V → K) (v : V → ℝ) (p : Matrix (U × V) Z ℝ)
    (h : ∀ f : Matrix (U × V) Z ℝ, (∀ x z, 0 ≤ f x z ∧ f x z ≤ 1) →
      |∑ z, ∑ x, p x z * (f x z - mean b v (fun y' => f (x.1,y') z) (b x.2))| ≤ d) :
    (∑ z, ∑ x, |p x z - redrawRight b v (p.col z) x|) ≤ 2*d := by
  have ht := sum_abs_of_tests
    (fun y : Z × (U × V) => p y.2 y.1 - redrawRight b v (p.col y.1) y.2) (d := d) (by
      intro g hg
      rw [Fintype.sum_prod_type]
      simp only [sub_mul,sum_sub_distrib]
      simp_rw [right_dual]
      simpa only [mul_sub,sum_sub_distrib,Matrix.col,Matrix.transpose_apply] using h (fun x z => g (z,x)) (fun x z => hg (z,x)))
  simpa only [Fintype.sum_prod_type] using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
