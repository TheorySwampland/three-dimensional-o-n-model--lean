module

import Mathlib.Tactic.Ring

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Near

/-! Separate exponential rates modulo sequences vanishing at infinity. The shift may skip a fixed number of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


def difference (p : ℕ) (c : ℝ) (x : ℕ → ℝ) (n : ℕ) := x (n+p) - c * x n

inductive Modes (p : ℕ) (S : Set ℝ) : (ℕ → ℝ) → Prop
  | small {x} : Tendsto x atTop (𝓝 0) → Modes p S x
  | lift {x c} : c ∈ S → Modes p S (difference p c x) → Modes p S x

variable {p : ℕ} {S U : Set ℝ} {x y : ℕ → ℝ}

theorem difference_comm (p : ℕ) (a b : ℝ) (x : ℕ → ℝ) :
    difference p a (difference p b x) = difference p b (difference p a x) := by
  funext n
  simp only [difference]
  ring

theorem Modes.step (h : Modes p S x) (a : ℝ) : Modes p S (difference p a x) := by
  induction h with
  | small h =>
    refine .small ?_
    simpa only [mul_zero,sub_zero] using! (h.comp (tendsto_add_atTop_nat p)).sub (h.const_mul a)
  | lift h _ ih =>
    apply Modes.lift h
    rw [difference_comm]
    exact ih

theorem Modes.add (h : Modes p S x) (g : Modes p S y) : Modes p S (fun n => x n + y n) := by
  have he (x y : ℕ → ℝ) (a : ℝ) : difference p a (fun n => x n + y n) =
      fun n => difference p a x n + difference p a y n := by
    funext n
    simp only [difference]
    ring
  induction h generalizing y with
  | small hx =>
    rename_i x
    induction g generalizing x with
    | small hy => exact .small (by simpa only [add_zero] using hx.add hy)
    | @lift _ a h _ ih =>
      apply Modes.lift h
      rw [he]
      apply ih
      simpa only [mul_zero,sub_zero] using! (hx.comp (tendsto_add_atTop_nat p)).sub (hx.const_mul a)
  | lift h _ ih =>
    apply Modes.lift h
    rw [he]
    exact ih (g.step _)

theorem Modes.mul (h : Modes p S x) (a : ℝ) : Modes p S (fun n => a * x n) := by
  induction h with
  | small h => exact .small (by simpa only [mul_zero] using h.const_mul a)
  | @lift x c h _ ih =>
    apply Modes.lift h
    have he : difference p c (fun n => a * x n) = fun n => a * difference p c x n := by
      funext n
      simp only [difference]
      ring
    rwa [he]

theorem Modes.sub (h : Modes p S x) (g : Modes p S y) : Modes p S (fun n => x n - y n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (g.mul (-1))

theorem modes_sum {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ)
    (h : ∀ i ∈ s, Modes p S (f i)) : Modes p S (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact .small tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Modes.disjoint (h : Modes p S x) (g : Modes p U x) (hd : Disjoint S U) :
    Tendsto x atTop (𝓝 0) := by
  induction h with
  | small hx => exact hx
  | @lift x a ha h ih =>
    have h₁ := ih (g.step a)
    clear ih h
    induction g with
    | small hx => exact hx
    | @lift x b hb g ig =>
      have hab : b-a ≠ 0 := sub_ne_zero.mpr (fun e => Set.disjoint_left.mp hd ha (e ▸ hb))
      have h₂ := ig (by
        rw [difference_comm p a b]
        simpa only [mul_zero,sub_zero] using!
          (h₁.comp (tendsto_add_atTop_nat p)).sub (h₁.const_mul b))
      have ht := (h₁.sub h₂).const_mul (b-a)⁻¹
      rw [sub_zero,mul_zero] at ht
      exact ht.congr fun n => by
        rw [show difference p a x n - difference p b x n = (b-a)*x n by
          simp only [difference]; ring,inv_mul_cancel_left₀ hab]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
