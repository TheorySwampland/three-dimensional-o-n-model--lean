module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Definition
import Mathlib.Tactic

/-! Identification of the mixed inner product with the angular test in the stationary pair law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

def denominator (N L : ℕ+) (β ρ : ℝ) (R : ℕ) : ℝ :=
  Real.sqrt (Shape.theta N L β R * Laplace.b N (2 * Laplace.kappa ρ R L))

theorem denominator_pos (N : ℕ+) (hβ : 0 ≤ β) (ρ : ℝ) (hR : 0 < R) (hL : Even L.val) :
    0 < denominator N L β ρ R :=
  Real.sqrt_pos.mpr (mul_pos (Shape.theta_pos N hβ hL hR) (Laplace.b_pos N _))

theorem mixed_independent (N L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    (∫ z, Affinity.U N L β R z * V N L ρ R z ∂Facing.independent N L β) =
      Angular.test N L β ρ R / denominator N L β ρ R := by
  rw [Angular.test, Stationary.integral_pair, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  change (Stationary.P N L β (Angular.time L R) z.1 z.2 / Real.sqrt (Shape.theta N L β R)) *
    (Laplace.angular (Laplace.kappa ρ R L) (normal z.1) (normal z.2) /
      Real.sqrt (Laplace.b N (2 * Laplace.kappa ρ R L))) = _
  rw [div_mul_div_comm, denominator, Real.sqrt_mul' _ (Laplace.b_pos _ _).le]
  rfl

theorem mixed (hN : 2 ≤ N.val) (L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    (∫ z, Affinity.U N L β R z * V N L ρ R z ∂Facing.reference N L β) =
      Angular.test N L β ρ R / denominator N L β ρ R := by
  refine Eq.trans (average hN β ((Affinity.U N L β R).continuous.stronglyMeasurable.mul
    (measurable_V N L ρ R).stronglyMeasurable) ?_) (mixed_independent N L β ρ R)
  intro g s v hs hv
  simp only [Affinity.U_turn, V, Frame.normal_turn g hs, Frame.normal_turn g hv,
    Laplace.V, Laplace.angular_act]

theorem inner_mixed (hN : 2 ≤ N.val) (L : ℕ+) (β ρ : ℝ) (R : ℕ) :
    ⟪Affinity.vector N L β R, vector N L β ρ R⟫_ℂ =
      ((Angular.test N L β ρ R / denominator N L β ρ R : ℝ) : ℂ) :=
  (Unitary.inner_of_real _ _ (Unitary.lift_ae (Facing.law N L β) β (Affinity.U N L β R))
    (Unitary.vector_ae _ _ (memLp_V N L β ρ R))).trans (congrArg Complex.ofReal (mixed hN L β ρ R))

theorem distance_sq (hN : 2 ≤ N.val) (hβ : 0 ≤ β) (ρ : ℝ) (hR : 0 < R) (hL : Even L.val) :
    ‖Affinity.vector N L β R - vector N L β ρ R‖ ^ 2 =
      2 * (1 - Angular.test N L β ρ R / denominator N L β ρ R) := by
  rw [norm_sub_sq (𝕜 := ℂ), Affinity.norm_vector N hβ hL hR, norm_vector hN, inner_mixed hN]
  change (1:ℝ) ^ 2 - 2 * (Angular.test N L β ρ R / denominator N L β ρ R) + 1 ^ 2 = _
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
