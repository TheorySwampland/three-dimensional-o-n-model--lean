module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Factor

/-! Remove the disconnected exterior, then restore the interior radii
and couplings by the XY comparison inequality. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open PhaseDiagram.XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g₀ g : Graph I E} {q f : I → ℝ}

theorem response_subgraph (h : Bond.Subgraph g₀ g) (q : I → ℝ) (x y : I) :
    response g q x y ≤ response g₀ q x y := by
  have hw (e) : g.weaken q e ≤ g₀.weaken q e := by
    rw [Graph.weaken, Graph.weaken, h.1, h.2.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.2.2 e)
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  rw [response, response, charge_eq g₀ h.1 h.2.1, fourier_eq, fourier_eq]
  exact mul_le_mul_of_nonneg_left (comparison _ (g.weaken_nonneg q) hw _ _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

variable [DecidableEq I]

theorem restore (h : Bond.Best g₀ g q f) (D : Finset I)
    (hh : ∀ e, 0 < g.weaken q e → (g.left e ∈ D ↔ g.right e ∈ D))
    (x y : I) (hx : x ∈ D) (hy : y ∈ D) :
    response g q x y ≤ response g₀ (Bond.single D) x y := by
  have hr : retain q D ≤ Bond.single D := by
    intro z
    by_cases hz : z ∈ D
    · simpa only [retain, Bond.single, hz, ite_true, Pi.one_apply] using h.le z
    simp [retain, Bond.single, hz]
  refine le_trans ?_ (response_subgraph h.sub _ x y)
  refine le_trans ?_ (response_mono g hr x y)
  rw [response, response, fourier_retain g q D hh x y hx hy,
    show retain q D x = q x from ite_eq_left hx,
    show retain q D y = q y from ite_eq_left hy]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
