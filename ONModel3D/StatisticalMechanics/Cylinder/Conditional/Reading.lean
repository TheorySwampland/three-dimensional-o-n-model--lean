module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Budget
import Mathlib.Tactic

/-! Integrated bounds for two local readings and for one cut of a third cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional

open Finset MeasureTheory
open Sign (action)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {N : ℕ+} {β h K A B E : ℝ} {p : Site →+ T} {a : T → T → ℝ}
  {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]
  {s t u : Finset T} {X Y Z : (T → Spin N) → (T → ℤˣ) → ℝ}


structure Reading {I : Type} (X : (I → Spin N) → (I → ℤˣ) → ℝ) (s : Finset I)
    (A : ℝ) : Prop where
  continuous : ∀ ε, Continuous fun σ => X σ ε
  valid : ∀ σ, Local (X σ) s A

omit [AddCommGroup T] [Fintype T] [DecidableEq T] in
theorem Reading.mono (hx : Reading X s A) (hs : s ⊆ t) (hA : A ≤ B) : Reading X t B :=
  ⟨hx.continuous, fun σ => (hx.valid σ).mono hs hA⟩

theorem Budget.bound_cov (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    Bound μ (fun σ => cov (action β p h) σ (X σ) (Y σ)) (2 * (A * B) * rect a s t) := by
  have hc := continuous_cov (H := action β p h) Sign.continuous_action hx.continuous hy.continuous
  have hm (σ) := cov_abs (action β p h) σ (hx.valid σ).bound (hy.valid σ).bound
  have hr := ha.rect_nonneg s t
  rcases le_total 1 (rect a s t) with h1 | h1
  · exact (Bound.of_abs μ hc (by positivity) hm).mono (le_mul_of_one_le_right (by positivity) h1)
  refine Bound.of_cut hc (continuous_link (H := action β p h) Sign.continuous_action s t)
    (by positivity) hr hm (fun σ => ?_) ?_
  · refine ((hx.valid σ).cov_le (hy.valid σ) hβ p h σ).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (mul_nonneg hA hB) one_le_two)
      (link_nonneg _ _ _ _)
  · exact (ha.integral_link Sign.continuous_action s t).trans
      (pow_le_pow_of_le_one hr h1 (by decide : 4 ≤ 8))

theorem Budget.bound_cut (ha : Budget μ (action β p h) K a) (hβ : 0 ≤ β)
    (hx : Reading X s A) (hy : Reading Y t B) (hz : Reading Z u E)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E) :
    Bound μ (fun σ => third (action β p h) σ (X σ) (Y σ) (Z σ))
      (6 * (A * B * E) * (rect a s u ^ 2 + rect a t u ^ 2)) := by
  let H := action (N := N) β p h
  have hh : Continuous H := Sign.continuous_action
  have hc := continuous_third hh hx.continuous hy.continuous hz.continuous
  have hl := continuous_link hh s u
  have hr := continuous_link hh t u
  refine Bound.of_cut hc (hl.add hr) (by positivity) (by positivity)
    (fun σ => third_abs H σ (hx.valid σ) (hy.valid σ) (hz.valid σ)) ?_ ?_
  · intro σ
    refine (third_cut hβ p h σ (hx.valid σ) (hy.valid σ) (hz.valid σ)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
      (add_nonneg (link_nonneg _ _ _ _) (link_nonneg _ _ _ _))
  · change (∫ σ, link H σ s u + link H σ t u ∂μ) ≤ _
    rw [integral_add (hl.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hr.integrable_of_hasCompactSupport (.of_compactSpace _))]
    refine (add_le_add (ha.integral_link hh s u) (ha.integral_link hh t u)).trans ?_
    simpa only [← pow_mul, Nat.reduceMul] using sum_fourth
      (sq_nonneg (rect a s u)) (sq_nonneg (rect a t u))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional
end
