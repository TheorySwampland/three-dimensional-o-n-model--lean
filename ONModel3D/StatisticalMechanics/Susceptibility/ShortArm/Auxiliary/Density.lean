module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Marginal
import Mathlib.Tactic

/-! Divide out the uncoupled auxiliary partition before taking a limit.
The resulting density is controlled by a continuous function independent
of the penalty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary

open MeasureTheory ExternalField
open LeeYang (prior continuous_projection projection)

variable {N : ℕ+} {K I : Type} [Fintype K] [Fintype I]

def scale (K : Type) [Fintype K] (a : Fin N) (R : ℝ) : ℂ :=
  ((∏ _k : K, z a R 0 : ℝ) : ℂ)

theorem scale_ne (K : Type) [Fintype K] (a : Fin N) (R : ℝ) : scale K a R ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ => (Pin.z_pos a R 0).ne')

def density (a : Fin N) (J : K → I → ℝ) (R : ℝ) (σ : I → Spin N) : ℝ :=
  ∏ k, z a R (projection (J k) a σ) / z a R 0

theorem continuous_density (a : Fin N) (J : K → I → ℝ) (R : ℝ) :
    Continuous (density a J R) :=
  continuous_finsetProd _ fun k _ =>
    ((z_continuous a R).comp (continuous_projection (J k) a)).div_const _

theorem density_nonneg (a : Fin N) (J : K → I → ℝ) (R : ℝ) (σ : I → Spin N) :
    0 ≤ density a J R σ :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Pin.z_pos a R _).le (Pin.z_pos a R 0).le

theorem density_le (a : Fin N) (J : K → I → ℝ) (R : ℝ) (σ : I → Spin N) :
    density a J R σ ≤ ∏ k, Real.exp |projection (J k) a σ| :=
  Finset.prod_le_prod₀
    (fun _ _ => div_nonneg (Pin.z_pos a R _).le (Pin.z_pos a R 0).le)
    (fun _ _ => Pin.ratio_le a R _)

theorem scaled (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (R : ℝ) {X : Pattern N Λ → ℂ} (hX : Continuous X) :
    integral (lift β a Λ w J R) (includeLeft K X) / scale K a R =
      ∫ σ, X σ * (Real.exp (ExternalField.action β Λ w 0 σ) : ℂ) *
        (density a J R σ : ℂ) ∂prior ↥Λ N := by
  rw [marginal β a Λ w J R hX, ← integral_div]
  simp only [scale, density, Finset.prod_div_distrib, Complex.ofReal_div, mul_div_assoc]

theorem wire_integral (β : ℝ) (a : Fin N) (Λ : Finset Site) (w : Profile N)
    (J : K → ↥Λ → ℝ) (X : Pattern N Λ → ℂ) :
    integral (Wire.action β a Λ w J) X =
      ∫ σ, X σ * (Real.exp (ExternalField.action β Λ w 0 σ) : ℂ) *
        (Real.exp (Wire.extra a J σ) : ℂ) ∂prior ↥Λ N := by
  simp only [integral, Wire.action, Real.exp_add, Complex.ofReal_mul, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary
end
