module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Mixed
import Mathlib.Tactic

/-! The angular test denominator has a finite nonzero limit at each fixed aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

def floor (N : ℕ+) (R : ℕ) : ℝ := Real.exp (-Shape.d N * Shape.B R / 2)

def factor (N : ℕ+) (R : ℕ) : ℝ := (2 : ℝ) ^ (-Shape.d N) / floor N R

theorem floor_pos (N : ℕ+) (R : ℕ) : 0 < floor N R := Real.exp_pos _

theorem floor_le (N : ℕ+) (hR : 0 < R) : floor N R ≤ 1 := by
  refine Real.exp_le_one_iff.mpr ?_
  rw [neg_mul, neg_div]
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (Shape.d_nonneg N) (Shape.B_nonneg hR)) zero_le_two)

theorem factor_pos (N : ℕ+) (R : ℕ) : 0 < factor N R :=
  div_pos (by positivity) (floor_pos N R)

theorem factor_sq (N : ℕ+) (R : ℕ) :
    factor N R ^ 2 = Real.exp (Shape.d N * Shape.B R) / (4 : ℝ) ^ Shape.d N := by
  have h₁ : (4 : ℝ) ^ Shape.d N = ((2 : ℝ) ^ Shape.d N) ^ 2 := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
      Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h₂ : floor N R ^ 2 = (Real.exp (Shape.d N * Shape.B R))⁻¹ := by
    rw [floor, sq, ← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  rw [factor, div_pow, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), inv_pow, h₁, h₂, inv_div_inv]

theorem product_identity (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hR : 0 < R) :
    Shape.theta N L β R / Shape.scale N L ρ R *
      ((2 * Laplace.kappa ρ R L) ^ Shape.d N * Laplace.b N (2 * Laplace.kappa ρ R L)) *
      (factor N R ^ 2 / Shape.cN N) =
    Shape.theta N L β R * Laplace.b N (2 * Laplace.kappa ρ R L) := by
  have hp : 0 < ρ * L.val / R := by have := Shape.width_pos L; positivity
  have hk : (2 * Laplace.kappa ρ R L) ^ Shape.d N =
      (4:ℝ) ^ Shape.d N * (ρ * L.val / R) ^ Shape.d N := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hp.le, Laplace.kappa]
    congr 1
    ring
  have hc := Shape.cN_pos N
  rw [hk, factor_sq, Shape.scale]
  field_simp

theorem denominator_limit (hρ : 0 < ρ) (hA : Shape.Asymptotic N β ρ) (hR : 0 < R) :
    Tendsto (fun L => denominator N L β ρ R) Shape.widths (𝓝 (factor N R)) := by
  have hk := Laplace.kappa_limit hρ hR (L := fun L => L)
    (show Tendsto id Shape.widths atTop from tendsto_id.mono_left Shape.widths_le)
  have hb := (Laplace.asymptotic N).comp (hk.const_mul_atTop zero_lt_two)
  have hp := ((hA R hR).mul hb).mul_const (factor N R ^ 2 / Shape.cN N)
  rw [one_mul, mul_div_cancel₀ _ (Shape.cN_pos N).ne'] at hp
  have hs := hp.sqrt
  rw [Real.sqrt_sq (factor_pos N R).le] at hs
  refine hs.congr fun L => ?_
  exact congrArg Real.sqrt (product_identity N L β hρ hR)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
