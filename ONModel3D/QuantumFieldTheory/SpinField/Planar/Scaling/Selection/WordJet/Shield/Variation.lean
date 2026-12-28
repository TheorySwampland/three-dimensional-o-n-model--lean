module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparison of two conditional copies via the total variation of
one sample. The base record has the same law on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset
open scoped Classical

variable {Ω B : Type} {s : Finset Ω} {q r : Ω → ℝ} {b : Ω → B} {T δ : ℝ}
    {σ : Ω → Ω → Ω}

theorem kernel_fee (hq : ∀ x ∈ s, 0 ≤ q x) (b : Ω → B) (F : Ω → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, |F x * kernel s q b x y| ≤ ∑ x ∈ s, |F x| := by
  refine sum_le_sum fun x _ => ?_
  refine le_trans ?_ (mul_le_of_le_one_right (abs_nonneg (F x)) (kernel_le_one s q b x))
  rw [mul_sum]
  exact sum_le_sum fun y hy => by rw [abs_mul, abs_of_nonneg (kernel_nonneg hq b x hy)]

theorem twin_difference (h : ∀ x ∈ s, mass s q b x = mass s r b x)
    {x y : Ω} (hx : x ∈ s) :
    twin s q b x y - twin s r b x y =
      (q x-r x) * kernel s q b x y + (q y-r y) * kernel s r b y x := by
  by_cases he : b x = b y
  · have h₀ : mass s r b y = mass s r b x := by simp only [mass, he]
    simp only [twin, kernel, h x hx, h₀, he, ↓reduceIte]
    ring
  simp only [twin, kernel, he, Ne.symm he, ↓reduceIte, mul_zero, sub_self, add_zero]

theorem twin_variation (hq : ∀ x ∈ s, 0 ≤ q x) (hr : ∀ x ∈ s, 0 ≤ r x)
    (hm : ∀ x ∈ s, mass s q b x = mass s r b x) :
    ∑ x ∈ s, ∑ y ∈ s, |twin s q b x y - twin s r b x y| ≤ 2 * ∑ x ∈ s, |q x-r x| := by
  have h₁ := kernel_fee hq b (fun x => q x-r x)
  have h₂ := kernel_fee hr b (fun x => q x-r x)
  rw [sum_comm] at h₂
  rw [two_mul]
  refine le_trans ?_ (add_le_add h₁ h₂)
  simp only [← sum_add_distrib]
  refine sum_le_sum fun x hx => sum_le_sum fun y _ => ?_
  rw [twin_difference hm hx]
  exact abs_add_le _ _

theorem total_variation (hq : ∀ x ∈ s, 0 ≤ q x) (hr : ∀ x ∈ s, 0 ≤ r x)
    (hm : ∀ x ∈ s, mass s q b x = mass s r b x) (ht : 0 ≤ T)
    {G : Ω → Ω → ℝ} (hg : ∀ x y, |G x y| ≤ T) :
    |total s q b G - total s r b G| ≤ T * (2 * ∑ x ∈ s, |q x-r x|) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (twin_variation hq hr hm) ht)
  unfold total
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hg x y) (abs_nonneg _)

/-- Exact exchange symmetry is needed only on the conditional product
law. Twice the one-copy variation is paid in each direction. -/
theorem mix_of_product (hq : ∀ x ∈ s, 0 ≤ q x) (hr : ∀ x ∈ s, 0 ≤ r x)
    (hm : ∀ x ∈ s, mass s q b x = mass s r b x) (hd : ∑ x ∈ s, |q x-r x| ≤ δ)
    (hs : ∀ G, total s r b G = total s r b (fun x y => G (σ x y) (σ y x))) :
    mix s q b σ (4*δ) := by
  intro T ht G hg
  have h₁ := total_variation hq hr hm ht hg
  have h₂ := total_variation hq hr hm ht (fun x y => hg (σ x y) (σ y x))
  rw [abs_sub_comm] at h₂
  rw [hs G] at h₁
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans
    (by linarith only [mul_le_mul_of_nonneg_left hd ht]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
