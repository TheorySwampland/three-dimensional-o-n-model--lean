module

public import ONModel3D.StatisticalMechanics.CenterKernel.Test
import Mathlib.Tactic.Ring

/-! Orthogonality at a fixed intermediate observation, as in
center-kernel/latent.md, lines 20–27. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory

theorem weighted_increment {N : ℕ+} {m : Measure (SpinConfiguration N)} [IsFiniteMeasure m]
    {r s f : SpinConfiguration N → ℝ} (hr : Continuous r) (hs : Continuous s)
    (hf : Continuous f) (hn : ∀ σ, 0 ≤ f σ) (a : ℝ)
    (he : (∫ σ, (a - r σ) * f σ * s σ ∂m) = ∫ σ, (a - r σ) * f σ * a ∂m) :
    (∫ σ, (a - r σ)^2 * f σ ∂m) ≤ ∫ σ, (s σ - r σ)^2 * f σ ∂m := by
  have hi {g : SpinConfiguration N → ℝ} (hg : Continuous g) : Integrable g m :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hp (σ) : (s σ - r σ)^2 * f σ =
      ((a - r σ)^2 * f σ + (s σ - a)^2 * f σ) +
        2 * ((a - r σ) * f σ * s σ - (a - r σ) * f σ * a) := by ring
  simp only [hp]
  rw [integral_add (hi (by fun_prop)) (hi (by fun_prop)), integral_const_mul,
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)), he, sub_self, mul_zero, add_zero,
    integral_add (hi (by fun_prop)) (hi (by fun_prop))]
  exact le_add_of_nonneg_right (integral_nonneg fun σ => mul_nonneg (sq_nonneg _) (hn σ))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
