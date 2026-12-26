module

public import ONModel3D.StatisticalMechanics.Cylinder.Stationary.Pair
public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The stationary correlation moments are positive and form a convex sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary

open MeasureTheory FixedCenter FixedCenter.Large
open scoped ENNReal ComplexConjugate

variable {N L : ℕ+} {β : ℝ} {m n : ℕ}

def weighted (β : ℝ) (f : C(Layer N L, ℝ)) : Wave N L :=
  ⟨fun x => ((wave N L β x * f x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp ((wave N L β).continuous.mul f.continuous)⟩

def moment (β : ℝ) (f : C(Layer N L, ℝ)) (m : ℕ) :=
  Charge.moment (Vacuum.law N L)
    (Charge.op (Vacuum.law N L) (Vacuum.K N L β)) (weighted β f) m /
      Vacuum.lead N L β ^ m

theorem moment_zero (β : ℝ) (f : C(Layer N L, ℝ)) :
    moment β f 0 = ∫ x, f x ^ 2 ∂law N L β := by
  rw [moment, pow_zero, div_one, Charge.moment_zero, integral_law_real]
  simp only [weighted, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, mul_pow]

theorem moment_nonneg (hβ : 0 ≤ β) (f : C(Layer N L, ℝ)) (n : ℕ) : 0 ≤ moment β f n :=
  div_nonneg ((Spectral.positive N L hβ).moment_nonneg _ _)
    (pow_pos (Vacuum.lead_pos _ _ _) _).le

theorem moment_logconvex (hβ : 0 ≤ β) (f : C(Layer N L, ℝ)) (n : ℕ) :
    moment β f (n+1) ^ 2 ≤ moment β f n * moment β f (n+2) := by
  unfold moment
  rw [div_pow, div_mul_div_comm, ← pow_add, ← pow_mul,
    show n + (n+2) = (n+1)*2 by omega]
  exact div_le_div_of_nonneg_right ((Spectral.positive N L hβ).moment_sq_le _ _)
    (pow_pos (Vacuum.lead_pos _ _ _) _).le

theorem moment_convex (hβ : 0 ≤ β) (f : C(Layer N L, ℝ)) (n : ℕ) :
    2 * moment β f (n+1) ≤ moment β f n + moment β f (n+2) := by
  apply le_of_sq_le_sq _ (add_nonneg (moment_nonneg hβ _ _) (moment_nonneg hβ _ _))
  linarith only [moment_logconvex hβ f n, sq_nonneg (moment β f n - moment β f (n+2))]

theorem moment_step (hβ : 0 ≤ β) (f : C(Layer N L, ℝ)) (n : ℕ) :
    moment β f 0 - moment β f n ≤ (n : ℝ) * (moment β f 0 - moment β f 1) := by
  have h (k : ℕ) : moment β f k - moment β f (k+1) ≤ moment β f 0 - moment β f 1 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => linarith only [ih, moment_convex hβ f k]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih, h n]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Stationary
end
