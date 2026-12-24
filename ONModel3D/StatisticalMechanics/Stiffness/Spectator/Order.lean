module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Split
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Count

/-! A change of the weights of a gas to first order, with a quadratic remainder -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal

variable {L A : Type*} [AddCommMonoid A] {μ : L → A} {ρ κ₁ κ₂ : L → ℝ≥0∞} {F : A → ℝ≥0∞} {m : A}

/-- The first order is a lower bound. -/
theorem soup_first (ρ κ : L → ℝ≥0∞) (F : A → ℝ≥0∞) (m : A) :
    soup μ ρ F m + soup μ ρ (step μ κ F) m ≤ soup μ (ρ + κ) F m := by
  rw [soup_weight_add, ← soup_add]
  exact soup_mono le_rfl (fun m => add_step_le_soup) m

/-- The first order with a quadratic remainder. -/
theorem soup_second {r : ℝ≥0∞} (hr : ∀ l, κ₁ l ≤ r * κ₂ l) (hκ : κ₁ ≤ κ₂) :
    soup μ (ρ + κ₁) F m ≤ soup μ ρ F m + soup μ ρ (step μ κ₁ F) m +
      2 * r ^ 2 * soup μ (ρ + (κ₂ + κ₂)) F m := by
  have h1 (m : A) : soup μ κ₁ F m ≤ F m + step μ κ₁ F m +
      2 * r ^ 2 * soup μ (κ₂ + κ₂) F m := by
    refine soup_le_add_step.trans ?_
    rw [add_assoc]
    refine add_le_add le_rfl (soup_le_add_step.trans (add_le_add le_rfl ?_))
    have h2 : step μ κ₁ (step μ κ₁ F) ≤ fun m => r ^ 2 * step μ κ₂ (step μ κ₂ F) m := by
      have h3 (F G : A → ℝ≥0∞) (hF : F ≤ G) : step μ κ₁ F ≤ fun m => r * step μ κ₂ G m := fun m => by
        simp only [step, ← ENNReal.tsum_mul_left, ← mul_assoc]
        exact tsum_le_tsum fun l => mul_le_mul' (hr l) (hF _)
      refine (h3 _ _ (h3 F F le_rfl)).trans (le_of_eq ?_)
      simp only [step_const_mul]
      funext m
      ring
    refine (soup_mono hκ h2 m).trans ?_
    rw [soup_const_mul]
    have h4 : soup μ κ₂ (step μ κ₂ (step μ κ₂ F)) m ≤ 2 * soup μ (κ₂ + κ₂) F m := by
      rw [soup_weight_add, ← soup_const_mul]
      exact soup_mono le_rfl (fun m => step_step_le_soup) m
    exact (mul_le_mul' le_rfl h4).trans_eq (by ring)
  rw [soup_weight_add, soup_weight_add (σ := κ₂ + κ₂), ← soup_const_mul, ← soup_add, ← soup_add]
  exact soup_mono le_rfl h1 m

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
