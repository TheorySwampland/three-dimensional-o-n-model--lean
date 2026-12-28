module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Products
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace the conditioned legs one by one. After the replacements
there is one density change. All mixed subproducts use their own
second-moment bounds on the same joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine

open Finset PowerSeries

variable {Ω I : Type} [DecidableEq I] {s : Finset Ω} {u T : Finset I} {k : ℕ}
    {q A : Ω → ℝ} {f g : Ω → I → Direction} {B W δ : ℝ} {ρ σ : Ω → Direction}

def mix (T : Finset I) (f g : Ω → I → Direction) (x : Ω) (i : I) : Direction :=
  if i ∈ T then f x i else g x i

theorem full (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (ρ : Ω → Direction)
    (u : Finset I) (f g : Ω → I → Direction) :
    value s q k ρ u (mix u f g) = value s q k ρ u f := by
  unfold value
  exact sum_congr rfl fun x _ => by
    rw [prod_congr rfl (show ∀ i ∈ u, mix u f g x i = f x i from
      fun i hi => ite_eq_left hi)]

theorem empty (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (ρ : Ω → Direction)
    (u : Finset I) (f g : Ω → I → Direction) :
    value s q k ρ u (mix ∅ f g) = value s q k ρ u g := by simp [value, mix]

theorem step (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (ρ : Ω → Direction) {i : I}
    (hi : i ∈ u) (ht : i ∉ T) (f g : Ω → I → Direction) :
    value s q k ρ u (mix (insert i T) f g) - value s q k ρ u (mix T f g) =
      value s q k (fun x => ρ x * (f x i - g x i)) (u.erase i) (mix T f g) := by
  unfold value
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hrest : (∏ j ∈ u.erase i, mix (insert i T) f g x j) =
      ∏ j ∈ u.erase i, mix T f g x j :=
    prod_congr rfl fun j hj => by simp only [mix, mem_insert, (mem_erase.mp hj).1, false_or]
  rw [← mul_prod_erase _ _ hi, ← mul_prod_erase _ (mix T f g x) hi, hrest,
    show mix (insert i T) f g x i = f x i from ite_eq_left (mem_insert_self _ _),
    show mix T f g x i = g x i from ite_eq_right ht, ← mul_sub, ← map_sub]
  congr 2
  ring

/-- The error test is on one leg with its density. At the middle
of a replacement the rest of the word still consists of forecasts. -/
structure Adjacent (s : Finset Ω) (q : Ω → ℝ) (k : ℕ) (u : Finset I)
    (ρ σ : Ω → Direction) (f g : Ω → I → Direction)
    (A : Ω → ℝ) (B W δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  mixed : ∀ T ⊆ u, Control s q k u (mix T f g) A B W
  density : ∑ x ∈ s, q x * testNorm k 1 (ρ x - σ x)^4 ≤ δ^4
  leg : ∀ T ⊆ u, ∀ i ∈ u, i ∉ T →
    Small s q k (u.erase i) (mix T f g) (fun x => ρ x * (f x i - g x i)) δ

theorem Adjacent.bound (h : Adjacent s q k u ρ σ f g A B W δ) :
    |value s q k ρ u f - value s q k σ u g| ≤
      (u.card+1:ℝ) * (δ * W * (2*B)^u.card) := by
  let M := δ * W * (2*B)^u.card
  have h₀ := h.mixed ∅ (empty_subset _)
  have ht : |value s q k ρ u (mix u f g) - value s q k ρ u (mix ∅ f g)| ≤
      ∑ _ ∈ u, M := by
    refine Critical.Activation.telescope u (fun T => value s q k ρ u (mix T f g)) (fun _ => M) ?_
    intro T hT i hi hx
    rw [step _ _ _ _ hi hx]
    have hb := (h.leg T hT i hi hx).bound
      ((h.mixed T hT).restrict (erase_subset i u)) h.nonneg
    refine hb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_
      (card_le_card (erase_subset i u))) (mul_nonneg h.nonneg h₀.cost))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) h₀.base
  rw [full, empty, sum_const, nsmul_eq_mul] at ht
  have hd : |value s q k ρ u g - value s q k σ u g| ≤ M := by
    have h₁ := h₀.bound (fun x => ρ x - σ x) h.nonneg h.density
    rw [empty] at h₁
    simp only [value, sub_mul, map_sub, mul_sub, sum_sub_distrib] at h₁
    exact h₁
  rw [add_mul, one_mul]
  exact (abs_sub_le _ (value s q k ρ u g) _).trans (add_le_add ht hd)

/-- The telescoping factor is absorbed into a fixed exponential in
the number of legs, uniformly in the order k. -/
theorem Adjacent.uniform (h : Adjacent s q k u ρ σ f g A B W δ) :
    |value s q k ρ u f - value s q k σ u g| ≤ δ * W * (4*B)^u.card := by
  have h₀ := h.mixed ∅ (empty_subset _)
  have hcard : (u.card+1:ℝ) ≤ 2^u.card := by exact_mod_cast (show u.card+1 ≤ 2^u.card from u.card.lt_two_pow_self)
  have hpos := zero_le_one.trans h₀.base
  refine h.bound.trans ((mul_le_mul_of_nonneg_right hcard
    (mul_nonneg (mul_nonneg h.nonneg h₀.cost) (by positivity))).trans_eq ?_)
  rw [mul_left_comm, ← mul_pow, show 2 * (2*B) = 4*B by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine
