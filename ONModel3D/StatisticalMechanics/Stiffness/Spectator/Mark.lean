module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Physical
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Order

/-! One marked loop of the third colour. The marked integral is the first-order term
of a change of the weights, with a second-order remainder on one side and no
error on the other -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ} {κ κ₁ κ₂ ρ : Ring I E → ℝ≥0∞}

/-- The integral without rotation, with one loop of the third colour of weight `κ`. -/
def mark (a b c : Fin N) (u v : E → I) (J : E → ℝ) (h : I → ℝ) (κ : Ring I E → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ σ, ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
    (gas u v (plain u v J h) (step (ringVisits u v) κ (axial (component c σ))) *
      planePart a b u v J h 0 σ) ∂prior I N

theorem measurable_mark (ρ κ : Ring I E → ℝ≥0∞) : Measurable fun σ : I → Spin N =>
    ENNReal.ofReal (Real.exp (rest a b c u v J σ)) *
      (gas u v ρ (step (ringVisits u v) κ (axial (component c σ))) * planePart a b u v J h 0 σ) :=
  (continuous_rest.rexp).measurable.ennreal_ofReal.mul ((measurable_soup
    (fun m => measurable_iterate (measurable_axial (c := c)) 1 m) 0).mul (measurable_planePart 0))

theorem mark_mono (hκ : κ₁ ≤ κ₂) : mark a b c u v J h κ₁ ≤ mark a b c u v J h κ₂ :=
  lintegral_mono fun _ => mul_le_mul' le_rfl
    (mul_le_mul' (soup_mono le_rfl (step_mono hκ le_rfl) 0) le_rfl)

theorem mark_add (κ₁ κ₂ : Ring I E → ℝ≥0∞) :
    mark a b c u v J h (κ₁ + κ₂) = mark a b c u v J h κ₁ + mark a b c u v J h κ₂ := by
  rw [mark, mark, mark, ← lintegral_add_left (measurable_mark _ _)]
  refine lintegral_congr fun σ => ?_
  rw [step_weight_add, gas, soup_add, gas, gas]
  ring

theorem mark_const_mul (r : ℝ≥0∞) (κ : Ring I E → ℝ≥0∞) :
    mark a b c u v J h (fun l => r * κ l) = r * mark a b c u v J h κ := by
  rw [mark, mark, ← lintegral_const_mul _ (measurable_mark _ _)]
  refine lintegral_congr fun σ => ?_
  have h : step (ringVisits u v) (fun l => r * κ l) (axial (component c σ)) =
      fun m => r * step (ringVisits u v) κ (axial (component c σ)) m := by
    funext m
    simp only [step, ← ENNReal.tsum_mul_left, mul_assoc]
  rw [h, gas_const_mul]
  ring

omit [DecidableEq I] in
theorem planePart_mono (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) (σ : I → Spin N) :
    planePart a b u v J h 0 σ ≤ planePart a b u v J h α σ := by
  rw [planePart_zero, planePart_eq α]
  refine (one_mul _).symm.trans_le (mul_le_mul' ?_ le_rfl)
  exact ENNReal.one_le_ofReal.mpr (one_le_localRatio hJ hh α σ)

/-- The first order is a lower bound, also in the presence of a rotation. -/
theorem add_mark_le (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (hρ : plain u v J h + κ ≤ ρ) :
    colour a b c u v J J h α (plain u v J h) + mark a b c u v J h κ ≤ colour a b c u v J J h α ρ := by
  rw [colour, mark, ← lintegral_add_left (measurable_colour _)]
  refine lintegral_mono fun σ => ?_
  have h1 : gas u v (plain u v J h) (axial (component c σ)) +
      gas u v (plain u v J h) (step (ringVisits u v) κ (axial (component c σ))) ≤
        gas u v ρ (axial (component c σ)) := by
    exact (soup_first _ _ _ _).trans (soup_mono hρ le_rfl 0)
  rw [← mul_add]
  refine mul_le_mul' le_rfl ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul' le_rfl (planePart_mono hJ hh α σ))) ?_
  rw [← add_mul]
  exact mul_le_mul' h1 le_rfl

/-- The first order with a quadratic remainder. -/
theorem colour_le_mark {r : ℝ≥0∞} (hr : ∀ l, κ₁ l ≤ r * κ₂ l) (hκ : κ₁ ≤ κ₂) :
    colour a b c u v J J h 0 (plain u v J h + κ₁) ≤ base a b c u v J h + mark a b c u v J h κ₁ +
      2 * r ^ 2 * colour a b c u v J J h 0 (plain u v J h + (κ₂ + κ₂)) := by
  rw [base, colour, colour, colour, mark, ← lintegral_const_mul _ (measurable_colour _),
    ← lintegral_add_left (measurable_colour _),
    ← lintegral_add_right _ ((measurable_colour _).const_mul _)]
  refine lintegral_mono fun σ => ?_
  have h5 : gas u v (plain u v J h + κ₁) (axial (component c σ)) ≤
      gas u v (plain u v J h) (axial (component c σ)) +
        gas u v (plain u v J h) (step (ringVisits u v) κ₁ (axial (component c σ))) +
          2 * r ^ 2 * gas u v (plain u v J h + (κ₂ + κ₂)) (axial (component c σ)) :=
    soup_second hr hκ
  refine (mul_le_mul' le_rfl (mul_le_mul' h5 le_rfl)).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
