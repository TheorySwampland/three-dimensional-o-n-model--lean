module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Integrable

/-! A common linear bound for the two radius regimes. Its three terms are
the first displacement moment, the high-count tail and a constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split MeasureTheory LeeYang PhaseDiagram
open Moderate.Coupling (Distinct both)

variable {N : ℕ+} {a b c d : Fin N} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J : E → ℝ} {D α β γ : ℝ}

def budget (u v : E → V) (J s : E → ℝ) (y : V → ℝ) (i : V) (K : ℕ) (α β γ : ℝ) :=
  α * (y i * imbalance u v J s y i) + β * tailMass u v J s y i K +
    γ * mass y (plus u v J s y)

variable (ha : Distinct a b c d) (h : Network u v J D) (s : E → ℝ) (i : V) (K : ℕ)
include h

theorem continuous_budget (α β γ : ℝ) : Continuous (fun y => budget u v J s y i K α β γ) :=
  ((continuous_const.mul ((continuous_apply i).mul (continuous_imbalance u v J s i))).add
    (continuous_const.mul (continuous_tailMass h s i K))).add
    (continuous_const.mul (continuous_mass u v J s))

theorem budget_nonneg (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (y : V → ℝ) (hy : Box y) :
    0 ≤ budget u v J s y i K α β γ := by
  have hx := imbalance_nonneg u v h.strength s hy i
  exact add_nonneg (add_nonneg (mul_nonneg hα (mul_nonneg (hy.pos i).le hx))
    (mul_nonneg hβ (tailMass_nonneg h s (box_mem hy) i K)))
    (mul_nonneg hγ (mass_pos h.strength u v s y).le)

include ha

theorem integral_budget (α β γ : ℝ) :
    (∫ η, Real.exp (exterior a b c d u v J η) *
      budget u v J s (total a b c d η) i K α β γ ∂prior V N) =
      α * (∫ η, weight a b c d u v J s η * shift u v J s (total a b c d η) i ∂prior V N) +
      β * (∫ η, weight a b c d u v J s η * tailAvg u v J s (total a b c d η) i K ∂prior V N) +
      γ * (∫ η, weight a b c d u v J s η ∂prior V N) := by
  have h₁ := (integrable_shift ha h s i).const_mul α
  have h₂ := (integrable_tail ha h s i K).const_mul β
  have h₃ := (integrable_weight a b c d u v J s).const_mul γ
  rw [← integral_const_mul, ← integral_const_mul β, ← integral_const_mul γ,
    ← integral_add h₁ h₂, ← integral_add _ h₃]
  rotate_left
  · exact h₁.add h₂
  refine integral_congr_ae ?_
  filter_upwards [ae_box (V := V) ha] with η hη
  simp only [budget, weight, ← mass_shift u v h.strength s hη, ← mass_tail h s hη]
  ring

theorem compare_budget {A F : (V → ℝ) → ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hm : ∀ y, Box y → mass y (plus u v J s y) * A y = F y)
    (hi : Integrable (fun η => F (total a b c d η)) (prior V N))
    (hn : ∀ y, Box y → 0 ≤ F y)
    (he : ∀ y, Box y → (∫ x, F (Function.update y i (both a b c d x)) ∂sphereLaw N) ≤
      ∫ x, budget u v J s (Function.update y i (both a b c d x)) i K α β γ ∂sphereLaw N) :
    (∫ η, weight a b c d u v J s η * A (total a b c d η) ∂prior V N) ≤
      Real.exp (2*D) ^ 2 * (
      α * (∫ η, weight a b c d u v J s η * shift u v J s (total a b c d η) i ∂prior V N) +
      β * (∫ η, weight a b c d u v J s η * tailAvg u v J s (total a b c d η) i K ∂prior V N) +
      γ * (∫ η, weight a b c d u v J s η ∂prior V N)) := by
  rw [← integral_congr_ae (weighted_ae ha u v J s hm), ← integral_budget ha h s i K]
  exact resample_le ha h i hi (continuous_integrable _ _ _ _ (continuous_budget h s i K α β γ))
    hn (budget_nonneg h s i K hα hβ hγ) he

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
