module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Layer.Bond
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A summable real Taylor feature expansion for the angular bond -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column

open Matrix NonGaussian
open Scaling.Equator.Loop.Time.Light.Slab
open Heat.Board
open scoped InnerProductSpace

private def term (x : ℝ) (k : ℕ) : ℝ := ((k.factorial : ℝ)⁻¹) * x^k

private theorem term_nonneg {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ term x k :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (pow_nonneg hx _)

private theorem term_sum (x : ℝ) : HasSum (term x) (Real.exp x) := by
  change HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * x^k) (Real.exp x)
  rw [Real.exp_eq_exp_ℝ]
  simpa only [smul_eq_mul] using
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x

private theorem term_norm_summable (x : ℝ) : Summable (fun k => ‖term x k‖) := by
  refine (term_sum |x|).summable.congr fun k => ?_
  have hk : 0 ≤ ((k.factorial : ℝ)⁻¹) := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [term, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_nonneg hk]

private theorem term_sqrt_summable {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun k => Real.sqrt (term x k)) := by
  have hs : Summable (fun k : ℕ => (((1/2 : ℝ)^k) + term (2*x) k)/2) := by
    simpa only [div_eq_mul_inv] using
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).add
        (term_sum (2*x)).summable).mul_right (2:ℝ)⁻¹
  refine hs.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) fun k => ?_
  let a := (1/2 : ℝ)^k
  let b := term (2*x) k
  have ha : 0 ≤ a := pow_nonneg (by norm_num) _
  have hb : 0 ≤ b := term_nonneg (mul_nonneg zero_le_two hx) k
  have hab : a*b = term x k := by
    dsimp only [a,b,term]
    rw [mul_pow (2 : ℝ) x]
    calc
      _ = ((k.factorial : ℝ)⁻¹) * (((1/2 : ℝ)^k * 2^k) * x^k) := by ring
      _ = _ := by rw [← mul_pow]; norm_num
  change Real.sqrt (term x k) ≤ (a+b)/2
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (div_nonneg (add_nonneg ha hb) zero_le_two)
  rw [Real.sq_sqrt (term_nonneg hx k), ← hab]
  nlinarith only [sq_nonneg (a-b)]

/-- Every angular bond Gram kernel admits the same summable Taylor
coefficients, with each real coordinate monomial bounded by one. -/
theorem taylor :
    ∃ C : ℝ, ∀ n : ℕ, ∃ (c : ℕ × ℕ → ℝ) (f : ℕ × ℕ → Angular.Bits n → ℝ),
      (∀ k, 0 ≤ c k) ∧ HasSum c C ∧ (∀ k i, |f k i| ≤ 1) ∧
        ∀ i j, HasSum (fun k => (c k)^2 * (f k i * f k j))
          ((Layer.gram n * (Layer.gram n)ᵀ) i j) := by
  let a (k : ℕ) := Real.sqrt (term betaChi k)
  let c (k : ℕ × ℕ) := a k.1 * a k.2
  have ha (k : ℕ) : 0 ≤ a k := Real.sqrt_nonneg _
  have hc : Summable c :=
    (term_sqrt_summable Threshold.betaChi_pos.le).mul_of_nonneg
      (term_sqrt_summable Threshold.betaChi_pos.le) ha ha
  refine ⟨∑' k, c k, fun n => ?_⟩
  let u (i : Angular.Bits n) := (Angular.canonical n i).val
  let f (k : ℕ × ℕ) (i : Angular.Bits n) : ℝ := (u i 0)^k.1 * (u i 1)^k.2
  refine ⟨c,f,fun k => mul_nonneg (ha _) (ha _),hc.hasSum,?_,?_⟩
  · have hu (i : Angular.Bits n) (r : Fin 2) : |u i r| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (u i) r).trans_eq
        (mem_sphere_zero_iff_norm.mp (Angular.canonical n i).property)
    intro k i
    change |(u i 0)^k.1 * (u i 1)^k.2| ≤ 1
    rw [abs_mul, abs_pow, abs_pow]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (hu i 0))
      (pow_nonneg (abs_nonneg _) _)).trans (by
        rw [one_mul]
        exact pow_le_one₀ (abs_nonneg _) (hu i 1))
  · intro i j
    let X := betaChi * u i 0 * u j 0
    let Y := betaChi * u i 1 * u j 1
    have hsum := (term_sum X).mul (term_sum Y)
      (summable_mul_of_summable_norm (term_norm_summable X) (term_norm_summable Y))
    have htotal : Real.exp X * Real.exp Y = (Layer.gram n * (Layer.gram n)ᵀ) i j := by
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, Layer.gram_eq, Kernel.bond, PiLp.inner_apply,
        Real.inner_apply, ← Real.exp_add, X, Y]
      congr 1
      change X+Y = betaChi * ∑ r : Fin 2, u i r * u j r
      rw [Fin.sum_univ_two, mul_add]
      simp only [X,Y,mul_assoc]
      rfl
    rw [← htotal]
    convert hsum using 1
    funext k
    have ha2 (k : ℕ) : (a k)^2 = term betaChi k :=
      Real.sq_sqrt (term_nonneg Threshold.betaChi_pos.le k)
    simp only [c,mul_pow,ha2]
    simp only [f, X, Y, term, mul_pow]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Column
end
