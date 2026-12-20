module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dirichlet
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Exponential

/-! Exponential moments of periodic discrete gradients under the normalized
O(N) law, and the resulting second and higher even moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

theorem shiftedWeight_line (hβ : 0 < β) (h : Fields N k) (t : ℝ) (η : Config N k) :
    Real.exp (t * pairing h η) * shiftedWeight β 0 η =
      shiftedWeight β ((-t / β) • h) η * Real.exp (t^2 * (energy h / β) / 2) := by
  rw [shiftedWeight_eq_exp,shiftedWeight_eq_exp,add_zero,energy_shift,
    ← Real.exp_add,← Real.exp_add]
  apply congrArg Real.exp
  field_simp
  ring

/-- The sign of the displacement is absorbed by the free real parameter. -/
theorem exponential_bound (hβ : 0 < β) (h : Fields N k) (t : ℝ) :
    (∫ η, Real.exp (t * pairing h η) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (t^2 * (energy h / β) / 2) := by
  apply (mul_le_mul_iff_left₀ (shiftedPartition_zero_pos N k β)).mp
  rw [← integral_shiftedWeight_zero]
  simp only [shiftedWeight_line hβ h t, integral_mul_const]
  rw [mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (gaussian_domination hβ.le _) (Real.exp_pos _).le

theorem pairing_second_moment (hβ : 0 < β) (h : Fields N k) :
    (∫ η, pairing h η ^ 2 ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ energy h / β :=
  second_moment_of_exponential_bound (continuous_pairing h)
    (div_nonneg (energy_nonneg h) hβ.le) (exponential_bound hβ h)

theorem pairing_even_moment (hβ : 0 < β) (h : Fields N k) (n : ℕ) :
    (∫ η, pairing h η ^ (2*n) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      ((2*n).factorial : ℝ) * Real.exp (1/2) * (energy h / β)^n :=
  even_moment_of_exponential_bound (continuous_pairing h)
    (div_nonneg (energy_nonneg h) hβ.le) (exponential_bound hβ h) n

theorem energy_single (j : Fin N) (u : DyadicTorus k → ℝ) :
    energy (Pi.single j u : Fields N k) = isingTorusDirichlet u := by
  rw [energy,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi,isingTorusDirichlet,isingTorusDirichletBilinear]
  · simp

theorem pairing_single (j : Fin N) (u : DyadicTorus k → ℝ) (η : Config N k) :
    pairing (Pi.single j u : Fields N k) η =
      isingTorusDirichletBilinear (component η j) u := by
  rw [pairing,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same,isingTorusDirichletBilinear_symm]
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi,isingTorusDirichletBilinear]
  · simp

theorem component_second_moment (hβ : 0 < β) (j : Fin N) (u : DyadicTorus k → ℝ) :
    (∫ η, isingTorusDirichletBilinear (component η j) u ^ 2
      ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤ isingTorusDirichlet u / β := by
  simpa only [pairing_single, energy_single] using
    pairing_second_moment hβ (Pi.single j u : Fields N k)

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
