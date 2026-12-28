module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Peak
import Mathlib.Tactic

/-! Bounds on the variance under the posterior signs and its mixed response to two local scores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K A B E : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]
  {s t u : Finset T} {X Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}


omit [DecidableEq T] in
theorem Bound.double {b : T → T → ℝ} {g : T → T → (T → Spin N) → ℝ}
    (hb : ∀ i j, Bound μ (g i j) (b i j)) :
    Bound μ (fun σ => (∑ i, ∑ j, g i j σ) / Fintype.card T)
      ((∑ i, ∑ j, b i j) / Fintype.card T) :=
  (Bound.sum (s := univ) (a := fun i => ∑ j, b i j) (f := fun i σ => ∑ j, g i j σ)
    fun i _ => Bound.sum (a := b i) (f := g i) fun j _ => hb i j).div_nat Fintype.card_pos

theorem Budget.bound_variance (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β) :
    Bound μ (fun σ => cov (action β p h) σ (sample σ) (sample σ))
      (8 * (49 * K) * Fintype.card T) := by
  let H := action (N := N) β p h
  have hx (x y : T) : Bound μ (fun σ => cov H σ (sample σ) (token x y σ)) (8 * (49 * K)) := by
    refine (ha.bound_sample hβ (token_reading N p x y) zero_le_one).mono ?_
    exact (mul_le_mul_of_nonneg_left (ha.pop_union x y) (by norm_num : (0:ℝ) ≤ 4 * 1)).trans_eq
      (by ring)
  have he (σ : T → Spin N) :
      cov H σ (sample σ) (sample σ) =
      (∑ x, ∑ y, cov H σ (sample σ) (token x y σ)) / Fintype.card T := by
    have hh (X : (T → ℤˣ) → ℝ) : cov H σ (sample σ) X =
        (∑ x, ∑ y, cov H σ X (token x y σ)) / Fintype.card T := by
      rw [sample_tokens, cov_add, cov_const, add_zero, cov_div, cov_sum]
      refine congrArg (· / (Fintype.card T : ℝ)) (sum_congr rfl fun x _ => ?_)
      rw [cov_sum]
      exact sum_congr rfl fun _ _ => cov_comm H σ _ _
    exact hh _
  change Bound μ (fun σ => cov H σ (sample σ) (sample σ)) _
  simp_rw [he]
  refine (Bound.double (b := fun _ _ => 8 * (49 * K))
    (g := fun x y σ => cov H σ (sample σ) (token x y σ)) hx).mono ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  apply le_of_eq
  field_simp

theorem Budget.bound_mixed (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    {i j : T} (hx : Reading X (near p i) B) (hy : Reading Y (near p j) E)
    (hb : 0 ≤ B) (he : 0 ≤ E) :
    Bound μ (fun σ => third (action β p h) σ (sample σ) (X σ) (Y σ))
      (6 * (B * E) * through (Conditional.wide p a) i j) := by
  let H := action (N := N) β p h
  let R := Conditional.wide p a
  let b x y := 6 * (B * E) * tree (two R i x y) (two R j x y) (R i j)
  have hxy (x y : T) : Bound μ (fun σ => third H σ (token x y σ) (X σ) (Y σ)) (b x y) := by
    refine (ha.bound_third hβ (token_reading N p x y) hx hy zero_le_one hb he).mono ?_
    have hd (l : T) : rect a (near p x ∪ near p y) (near p l) ≤ two R l x y := by
      dsimp only [R]
      rw [two, (ha.wide p).symm l x, (ha.wide p).symm l y]
      exact ha.rect_union _ _ _
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (tree_mono (ha.rect_nonneg _ _) (ha.rect_nonneg _ _)
      (ha.rect_nonneg _ _) (hd i) (hd j) le_rfl) (by positivity)
  have hf (σ : T → Spin N) :
      third H σ (sample σ) (X σ) (Y σ) =
      (∑ x, ∑ y, third H σ (token x y σ) (X σ) (Y σ)) / Fintype.card T := by
    rw [sample_tokens, third_add, third_const, add_zero, third_div, third_sum]
    exact congrArg (· / (Fintype.card T : ℝ)) (sum_congr rfl fun _ _ => third_sum H σ _ _ _ _)
  change Bound μ (fun σ => third H σ (sample σ) (X σ) (Y σ)) _
  simp_rw [hf]
  refine (Bound.double (b := b)
    (g := fun x y σ => third H σ (token x y σ) (X σ) (Y σ)) hxy).mono ?_
  simp only [b, ← mul_sum, through, mul_div_assoc, R, le_refl]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
