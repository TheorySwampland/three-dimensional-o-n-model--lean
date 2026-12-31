module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.CenteredMode
import ONModel3D.StatisticalMechanics.Cylinder.Selected.Gaussian
import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Regular
import Mathlib.Tactic

/-! One-step differences of the spin with an arbitrary homogeneous field.
Real tests of modulus at most one have second moment bounded by a multiple of the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Finset MeasureTheory
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)

variable {N L : ℕ+} {β ρ m t : ℝ} {r : ℕ} [NeZero r]

def stepTest (i : Fin N) (d : Fin 3) (f : Box L r → ℝ) (σ : Box L r → Spin N) :=
  ∑ x, f x * ((σ (x + step (prismMap (r * L.val) L.val) d)).val i - (σ x).val i)

theorem continuous_stepTest (i : Fin N) (d : Fin 3) (f : Box L r → ℝ) :
    Continuous (stepTest i d f) :=
  continuous_finsetSum _ fun x _ =>
    ((continuous_axis i _).sub (continuous_axis i x)).const_mul (f x)

theorem stepTest_exp (hβ : 0 < β) (hL : Even L.val) (i : Fin N) (d : Fin 3)
    (f : Box L r → ℝ) (z : ℝ) :
    (∫ σ, Real.exp (z * stepTest i d f σ) ∂ensemble N L β ρ m r t) ≤
      Real.exp ((∑ x, f x ^ 2) / (2 * β) * z ^ 2) := by
  let a : ℕ+ := ⟨r * L.val, Nat.mul_pos (NeZero.pos r) L.pos⟩
  have h := Selected.gaussian (a := a) (b := L) (d := L) hβ (hL.mul_left r) hL hL
    0 (field L ρ m t) i (fun e => if e.2 = d then -z * f e.1 else 0)
  simp only [Fintype.sum_prod_type (α₁ := High.Torus a L L) (α₂ := Fin 3)] at h
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, ite_pow,
    zero_pow (by decide : 2 ≠ 0), mul_pow, neg_sq, ← mul_sum] at h
  have he (σ : Box L r → Spin N) : z * stepTest i d f σ =
      ∑ x, -z * f x * ((σ x).val i -
        (σ (FixedCenter.Large.target (High.box a L L) (x,d))).val i) := by
    rw [stepTest, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    change _ = -z * f x * ((σ x).val i -
      (σ (x + step (prismMap (r * L.val) L.val) d)).val i)
    ring
  simp_rw [he]
  rw [mul_comm (z ^ 2), ← div_mul_eq_mul_div] at h
  exact h

theorem stepTest_square (hβ : 0 < β) (hL : Even L.val) (i : Fin N) (d : Fin 3)
    {f : Box L r → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    (∫ σ, stepTest i d f σ ^ 2 ∂ensemble N L β ρ m r t) ≤
      8 * (volume L r / (2 * β)) := by
  have hv := volume_pos L (NeZero.pos r)
  refine FixedCenter.Moderate.Record.second_moment_le (continuous_stepTest i d f)
    (by positivity) fun z => ?_
  refine (stepTest_exp hβ hL i d f z).trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity)) (sq_nonneg _)))
  calc
    ∑ x, f x ^ 2 ≤ ∑ _ : Box L r, (1 : ℝ) := sum_le_sum fun x _ => by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf x) 2
    _ = volume L r := by rw [sum_const, card_univ, nsmul_eq_mul, mul_one]; exact card_period L r

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
