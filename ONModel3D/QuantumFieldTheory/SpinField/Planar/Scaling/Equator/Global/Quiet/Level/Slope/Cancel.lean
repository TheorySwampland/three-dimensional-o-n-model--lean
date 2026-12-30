module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A displacement of the centre cancels the interaction of a short
addition with everything at a positive distance. The error is quadratic in
the length of the short addition, so it disappears after a subdivision. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
namespace Slope

open Finset

variable {A : C(Circle, ℝ) → ℝ} {a B δ s r ε : ℝ} {u f g : C(Circle, ℝ)} {z : Circle}

/-- A short addition near z does not feel a profile beyond the distance δ,
up to the depth of a paraboloid on the ball of radius s. -/
theorem short (h : Slope A a) (hr : r < s) (hs : s ≤ δ) (h0 : 0 ≤ s) (hB : 0 ≤ B)
    (hf : 0 ≤ f) (hz : ∀ w, r < dist w z → f w = 0)
    (hd : ∀ w, dist w z < δ → g w = 0) (hb : ∀ w, g w + B*s^2 ≤ B*δ^2) :
    A (u+f+g) - A (u+g) ≤ A (u+f) - A u + B*s^2*a := by
  let w : C(Circle, ℝ) := ⟨fun x => B * dist x z ^ 2,by fun_prop⟩
  let c : C(Circle, ℝ) := ⟨fun x => max (B * dist x z ^ 2 - B*s^2) 0,by fun_prop⟩
  have hc (x : Circle) (hx : dist x z < s) : c x = 0 :=
    max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg hx.le 2) hB))
  have hgc : g ≤ c := fun x => by
    change g x ≤ max (B * dist x z ^ 2 - B*s^2) 0
    by_cases hx : dist x z < δ
    · rw [hd x hx]
      exact le_max_right _ _
    · refine le_trans ?_ (le_max_left _ _)
      have hp := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (h0.trans hs) (not_lt.mp hx) 2) hB
      linarith only [hp,hb x]
  have hsup := h.super (u+g) f (c-g) z r s hr hf (fun x => sub_nonneg.mpr (hgc x)) hz fun x hx => by
    rw [ContinuousMap.sub_apply, hc x hx, hd x (hx.trans_le hs), sub_zero]
  rw [show u+g+(c-g) = u+c by abel, show u+g+f+(c-g) = u+f+c by abel,
    show u+g+f = u+f+g by abel] at hsup
  have h₁ : A (u+f+c) ≤ A (u+f) + 2*B*a := by
    rw [← h.bowl (w := w) B z fun _ => rfl]
    refine h.mono fun x => add_le_add_right (?_ : max (B * dist x z ^ 2 - B*s^2) 0 ≤
      B * dist x z ^ 2) ((u+f) x)
    exact max_le (sub_le_self _ (by positivity)) (by positivity)
  have h₂ : A u + 2*B*a ≤ A (u+c) + B*s^2*a := by
    rw [← h.bowl (w := w) B z fun _ => rfl]
    refine h.close fun x => ?_
    change u x + B * dist x z ^ 2 ≤ u x + max (B * dist x z ^ 2 - B*s^2) 0 + B*s^2
    linarith only [le_max_left (B * dist x z ^ 2 - B*s^2) 0]
  linarith only [hsup,h₁,h₂]

/-- The same for a finite sum of short additions. -/
theorem short_sum (h : Slope A a) {ι : Type*} (I : Finset ι) (p : ι → C(Circle, ℝ))
    (z : ι → Circle) (hr : r < s) (hs : s ≤ δ) (h0 : 0 ≤ s) (hB : 0 ≤ B)
    (hp : ∀ i ∈ I, 0 ≤ p i) (hz : ∀ i ∈ I, ∀ w, r < dist w (z i) → p i w = 0)
    (hd : ∀ i ∈ I, p i ≠ 0 → ∀ w, dist w (z i) < δ → g w = 0)
    (hb : ∀ w, g w + B*s^2 ≤ B*δ^2) (u : C(Circle, ℝ)) :
    A (u + ∑ i ∈ I, p i + g) - A (u+g) ≤ A (u + ∑ i ∈ I, p i) - A u + I.card * (B*s^2*a) := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty => simp
  | insert i I hi ih =>
    have h₁ : A (u + p i + g) - A (u+g) ≤ A (u + p i) - A u + B*s^2*a := by
      by_cases h0' : p i = 0
      · rw [h0', add_zero, sub_self, sub_self, zero_add]
        exact mul_nonneg (by positivity) h.nonneg
      · exact h.short hr hs h0 hB (hp i (mem_insert_self ..)) (hz i (mem_insert_self ..))
          (hd i (mem_insert_self ..) h0') hb
    have h₂ := ih (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => hz j (mem_insert_of_mem hj))
      (fun j hj => hd j (mem_insert_of_mem hj)) (u + p i)
    rw [sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, ← add_assoc]
    linarith only [h₁,h₂]

/-- Short additions raise the response at least as much on a larger profile. -/
theorem super_sum (h : Slope A a) {ι : Type*} (I : Finset ι) (p : ι → C(Circle, ℝ))
    (z : ι → Circle) (hr : r < s) (hp : ∀ i ∈ I, 0 ≤ p i) (hg : 0 ≤ g)
    (hz : ∀ i ∈ I, ∀ w, r < dist w (z i) → p i w = 0)
    (hd : ∀ i ∈ I, p i ≠ 0 → ∀ w, dist w (z i) < s → g w = 0) (u : C(Circle, ℝ)) :
    A (u + ∑ i ∈ I, p i) + A (u+g) ≤ A (u + ∑ i ∈ I, p i + g) + A u := by
  classical
  induction I using Finset.induction_on generalizing u with
  | empty => simp [add_comm]
  | insert i I hi ih =>
    have h₁ : A (u + p i) + A (u+g) ≤ A (u + p i + g) + A u := by
      by_cases h0' : p i = 0
      · rw [h0', add_zero, add_comm]
      · exact h.super u (p i) g (z i) r s hr (hp i (mem_insert_self ..)) hg
          (hz i (mem_insert_self ..)) (hd i (mem_insert_self ..) h0')
    have h₂ := ih (fun j hj => hp j (mem_insert_of_mem hj)) (fun j hj => hz j (mem_insert_of_mem hj))
      (fun j hj => hd j (mem_insert_of_mem hj)) (u + p i)
    rw [sum_insert hi, ← add_assoc]
    linarith only [h₁,h₂]

end Slope
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
