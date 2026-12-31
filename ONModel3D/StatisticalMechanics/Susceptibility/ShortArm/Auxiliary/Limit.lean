module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Density
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Pin.Result
import Mathlib.Tactic

/-! The normalized auxiliary-spin integrals converge to the wired model
for every continuous complex test of the original spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open MeasureTheory ExternalField Filter
open LeeYang (prior continuous_projection projection)
open scoped Topology

variable {N : ℕ+} {K I : Type} [Fintype K] [Fintype I]

theorem density_limit (a : Fin N) (J : K → I → ℝ) (σ : I → Spin N) :
    Tendsto (fun n : ℕ => density a J n σ) atTop (𝓝 (Real.exp (Wire.extra a J σ))) := by
  simp only [Wire.extra, Real.exp_sum, Real.exp_log (Real.cosh_pos _)]
  exact tendsto_finsetProd _ fun k _ => Pin.tendsto a (projection (J k) a σ)

theorem density_integral (a : Fin N) (J : K → I → ℝ) {Y : (I → Spin N) → ℂ}
    (hY : Continuous Y) :
    Tendsto (fun n : ℕ => ∫ σ, Y σ * (density a J n σ : ℂ) ∂prior I N)
      atTop (𝓝 (∫ σ, Y σ * (Real.exp (Wire.extra a J σ) : ℂ) ∂prior I N)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun σ => ‖Y σ‖ * ∏ k, Real.exp |projection (J k) a σ|) ?_ ?_ ?_ ?_
  · intro n
    exact (hY.mul (Complex.continuous_ofReal.comp
      (continuous_density a J n))).aestronglyMeasurable
  · exact (hY.norm.mul (continuous_finsetProd _ fun k _ =>
      (continuous_projection (J k) a).abs.rexp)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  · intro n
    refine ae_of_all _ fun σ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (density_nonneg a J n σ)]
    exact mul_le_mul_of_nonneg_left (density_le a J n σ) (norm_nonneg _)
  · refine ae_of_all _ fun σ => ?_
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (density_limit a J σ)).const_mul (Y σ)

theorem integral_limit (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) {X : Pattern N Λ → ℂ} (hX : Continuous X) :
    Tendsto (fun n : ℕ =>
      integral (lift β a Λ w J n) (includeLeft K X) / scale K a n)
      atTop (𝓝 (integral (Wire.action β a Λ w J) X)) := by
  simp only [scaled β a Λ w J _ hX, wire_integral]
  exact density_integral a J (hX.mul
    (Complex.continuous_ofReal.comp (Mixed.continuous_action β Λ w 0).rexp))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
end
