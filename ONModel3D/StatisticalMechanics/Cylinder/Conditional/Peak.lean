module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Square
import Mathlib.Tactic

/-! A row bound for the covariance of the full extensive square against a bounded local reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K A B E : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]
  {s t u : Finset T} {X Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}


def pop (p : Site →+ T) (a : T → T → ℝ) (s : Finset T) := ∑ x, rect a (near p x) s

omit [IsProbabilityMeasure μ] in
theorem Budget.pop_near (ha : Budget μ (action β p h) K a) (i : T) :
    pop p a (near p i) ≤ 49 * K := (ha.wide p).col i

omit [IsProbabilityMeasure μ] in
theorem Budget.pop_union (ha : Budget μ (action β p h) K a) (i j : T) :
    pop p a (near p i ∪ near p j) ≤ 2 * (49 * K) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (ha.pop_near i) (ha.pop_near j))
  rw [pop,pop,pop,← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    rw [ha.rect_comm _ (_ ∪ _), ha.rect_comm _ (near p i), ha.rect_comm _ (near p j)]
    exact ha.rect_union _ _ _

omit [Fintype T] in
theorem token_reading (N : ℕ+) (p : Site →+ T) (i j : T) :
    Reading (token (N := N) i j) (near p i ∪ near p j) 1 := by
  refine ⟨fun ε => (continuous_val i ε).mul (continuous_val j ε), fun σ => ?_⟩
  exact ((val_local i σ).mul (val_local j σ)).mono
    (union_subset_union (singleton_subset_iff.mpr (near_self p i)) (singleton_subset_iff.mpr
      (near_self p j))) (by norm_num)

theorem Budget.bound_sample (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    (hy : Reading Y t B) (hb : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (sample σ) (Y σ)) (4 * B * pop p a t) := by
  let H := action (N := N) β p h
  let b x := rect a (near p x) t
  have hx (x y : T) : Bound μ (fun σ => cov H σ (token x y σ) (Y σ))
      (2 * B * (b x + b y)) := by
    refine (ha.bound_cov hβ (token_reading N p x y) hy zero_le_one hb).mono ?_
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (ha.rect_union _ _ _) (by positivity)
  have he (σ : T → Spin N) :
      cov H σ (sample σ) (Y σ) =
      (∑ x, ∑ y, cov H σ (token x y σ) (Y σ)) / Fintype.card T := by
    rw [sample_tokens, cov_add, cov_const, add_zero, cov_div, cov_sum]
    exact congrArg (· / (Fintype.card T : ℝ)) (sum_congr rfl fun _ _ => cov_sum H σ _ _ _)
  change Bound μ (fun σ => cov H σ (sample σ) (Y σ)) _
  simp_rw [he]
  have hg := Bound.sum (s := univ) (a := fun x => ∑ y, 2 * B * (b x + b y))
    (f := fun x σ => ∑ y, cov H σ (token x y σ) (Y σ)) fun x _ =>
      Bound.sum (a := fun y => 2 * B * (b x + b y))
        (f := fun y σ => cov H σ (token x y σ) (Y σ)) fun y _ => hx x y
  refine (hg.div_nat (n := Fintype.card T) Fintype.card_pos).mono (le_of_eq ?_)
  change _ = 4 * B * ∑ x, b x
  simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  have hv : 0 < (Fintype.card T : ℝ) := by positivity
  field_simp
  ring

theorem Budget.sample_near (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    {i : T} (hy : Reading Y (near p i) B) (hb : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (sample σ) (Y σ)) (4 * B * (49 * K)) :=
  (ha.bound_sample hβ hy hb).mono
    (mul_le_mul_of_nonneg_left (ha.pop_near i) (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
