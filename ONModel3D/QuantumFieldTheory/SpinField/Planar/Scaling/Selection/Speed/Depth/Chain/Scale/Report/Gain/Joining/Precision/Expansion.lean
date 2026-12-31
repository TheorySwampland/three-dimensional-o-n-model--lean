module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Expansion
import Mathlib.Tactic.Positivity

/-! Separate the all-empty history from a finite signed expansion.
Multiplying every new attachment by y ≥ 1 pays for one factor of y
on each nonempty history, even when the first attachment occurs
arbitrarily late. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset
open Shield.Frontier.Letter
open Real (exp)
open scoped Classical

variable {I : Type} {n : ℕ} {y B t x z : ℝ} {S R : Finset I} {E : I → Finset I}

private theorem empty_attached (E : I → Finset I) (R : Finset I) :
    Attached E R ∅ := by
  intro U hU hu
  exact (hu.ne_empty (subset_empty.mp hU)).elim

private theorem scale_prod (hy : 1 ≤ y) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (V : Finset I) (hV : V ≠ ∅) :
    y*(∏ i ∈ V, w i) ≤ ∏ i ∈ V, y*w i := by
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hy (card_pos.mpr (ne_empty_iff_nonempty.mp hV)).ne')
    (prod_nonneg fun _ _ => hw _)

private theorem difference (hy : 1 ≤ y) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f g : Finset I → ℝ)
    (hx : x = ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i)*f V) :
    |y*(x-g ∅)| ≤ ∑ V ∈ S.powerset with Attached E R V,
      (∏ i ∈ V, y*w i) * |if V = ∅ then y*(f V-g V) else f V| := by
  let F := S.powerset.filter (Attached E R)
  have he : (∅ : Finset I) ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),empty_attached E R⟩
  have h0 : g ∅ = ∑ V ∈ F, (∏ i ∈ V, w i) * (if V = ∅ then g V else 0) := by
    simp only [mul_ite,mul_zero,sum_ite_eq',he,ite_true,prod_empty,one_mul]
  have hp : 0 ≤ y := zero_le_one.trans hy
  rw [hx,h0,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun V _ => ?_)
  by_cases hv : V = ∅
  · subst V
    simp
  rw [ite_eq_right hv,ite_eq_right hv,mul_zero,sub_zero,← mul_assoc,abs_mul,
    abs_of_nonneg (mul_nonneg hp (prod_nonneg fun _ _ => hw _))]
  exact mul_le_mul_of_nonneg_right (scale_prod hy w hw V hv) (abs_nonneg _)

/-- A signed finite partition. The baseline follows only the empty
choices. Activity costs are absolute and all signs stay in f. -/
inductive Stopped (B y : ℝ) : ℕ → ℝ → ℝ → ℝ → Prop
  | terminal {n : ℕ} {x : ℝ} (h : |x| ≤ B) : Stopped B y n 0 x x
  | next {I : Type} {S R : Finset I} {E : I → Finset I}
      {w : I → ℝ} {m : I → ℕ} {v r t x : ℝ} {n : ℕ} {f g : Finset I → ℝ}
      (hw : ∀ i, 0 ≤ w i)
      (ha : Anchored S R E (fun i => y*w i) m v (r*n)) (ht : t ≤ 1)
      (hx : x = ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i) * f V)
      (rest : ∀ V ∈ S.powerset, Attached E R V →
        Stopped B y (n + ∑ i ∈ V, m i) t (f V) (g V)) :
      Stopped B y n (r+t) x (g ∅)

theorem Stopped.expansion (h : Stopped B y n t x z) (hy : 1 ≤ y) :
    Expansion B n t x ∧ Expansion B n t (y*(x-z)) := by
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  induction h with
  | terminal h =>
    refine ⟨.terminal h,.terminal ?_⟩
    simpa only [sub_self,mul_zero,abs_zero] using
      (abs_nonneg _).trans h
  | @next I S R E w m v r t x n f g hw ha ht hx _ ih =>
    have hw' (i : I) := mul_nonneg hy₀ (hw i)
    constructor
    · refine .next (y := f) hw' ha ht ?_ (fun V hV hc => (ih V hV hc).1)
      rw [hx]
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun V _ => ?_)
      rw [abs_mul,abs_of_nonneg (prod_nonneg fun _ _ => hw _)]
      exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => hw _)
        (fun _ _ => le_mul_of_one_le_left (hw _) hy)) (abs_nonneg _)
    · refine .next (y := fun V => if V = ∅ then y*(f V-g V) else f V)
        hw' ha ht (difference hy w hw f g hx) ?_
      intro V hv hc
      split_ifs
      · exact (ih V hv hc).2
      · exact (ih V hv hc).1

theorem Stopped.error (h : Stopped B y n t x z) (hy : 1 ≤ y) (hB : 0 ≤ B) :
    y*|x-z| ≤ B * exp (t*n) := by
  have he := ((h.expansion hy).2).bound hB
  rwa [abs_mul,abs_of_nonneg (zero_le_one.trans hy)] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
