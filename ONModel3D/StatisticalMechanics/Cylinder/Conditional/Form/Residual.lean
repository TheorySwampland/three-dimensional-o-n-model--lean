module

public import ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form.Cost
import Mathlib.Tactic

/-! Variance remaining on the conditional sign orbit of a form.
One endpoint is free after summing the covariance estimate, so the
bound scales with the volume. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form

open Finset MeasureTheory
open Sign (axis action)
open FixedCenter.Large.Sign (flip Blind)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {β h K : ℝ} {p : Site →+ T} {c : Fin N}
    {d : T → T → ℝ} {w : T → ℝ} {a : T → T → ℝ}
    {μ : Measure (T → Spin N)} [IsProbabilityMeasure μ]

theorem bound_C (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (i : T) :
    Bound μ (fun σ => C d w β p h σ i) (8 * (49*K)) := by
  simpa only [C,mul_one] using sample_near hd ha hb (bit_reading N p i) zero_le_one

theorem bound_A (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) (i : T) :
    Bound μ (fun σ => A d w β p h σ i) (8 * (49*K)) := by
  simp_rw [A_eq]
  simpa only [one_mul, Function.comp_apply] using (bound_C hd ha hb i).mul
    ((continuous_apply i).comp Sign.continuous_axis) zero_le_one (fun σ => spin_le (σ i) 0)

theorem bound_variance (hd : Regular d w) (ha : Budget μ (action β p h) K a)
    (hb : 0 ≤ β) :
    Bound μ (fun σ => cov (action β p h) σ (sample d w σ) (sample d w σ))
      (32 * (49*K) * Fintype.card T) := by
  let H := action (N := N) β p h
  let g x y (σ : T → Spin N) := cov H σ (sample d w σ) (pair d w x y σ)
  let b x y := 8 * size d w x y * (2 * (49*K))
  have hx (x y : T) : Bound μ (g x y) (b x y) := by
    have hs := size_nonneg d w x y
    exact (bound_sample hd ha hb (pair_reading d w N p x y) hs).mono
      (mul_le_mul_of_nonneg_left (ha.pop_union x y) (by positivity))
  have he (σ : T → Spin N) : cov H σ (sample d w σ) (sample d w σ) = ∑ x, ∑ y, g x y σ := by
    rw [cov_sample]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => cov_comm H σ _ _
  change Bound μ (fun σ => cov H σ (sample d w σ) (sample d w σ)) _
  simp_rw [he]
  refine (Bound.sum (s := univ) (a := fun x => ∑ y, b x y) (f := fun x σ => ∑ y, g x y σ)
    fun x _ => Bound.sum (a := b x) (f := g x) fun y _ => hx x y).mono ?_
  have hk := ha.K_nonneg
  have ht := sum_le_sum (s := univ) fun x _ => (rows d w hd).row x
  simp only [b,← sum_mul,← mul_sum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 8))
    (by positivity : 0 ≤ 2 * (49*K))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem second_eq (d : T → T → ℝ) (w : T → ℝ) (β : ℝ) (p : Site →+ T) (h : ℝ)
    (σ : T → Spin N) :
    Sign.expectation (action β p h) (fun s => (value d w s - F d w β p h s)^2) σ =
      cov (action β p h) σ (sample d w σ) (sample d w σ) := by
  rw [expectation_eq]
  simp_rw [blind_F d w β p h _ σ]
  let H := action (N := N) β p h
  change mean H σ (fun ε => (sample d w σ ε - F d w β p h σ)^2) = _
  simp only [sq, sub_mul, mul_sub, mean_sub, mean_mul, mean_right, mean_const, F_mean, cov, H]
  ring

theorem variance_est (hd : Regular d w) (hb : 0 ≤ β)
    (ht : Tail (Ghost.law N β p h) (action β p h) K) :
    (∫ σ, (value d w σ - F d w β p h σ)^2 ∂Ghost.law N β p h) ≤
      32 * (49*K) * Fintype.card T := by
  obtain ⟨a,ha⟩ := ht.budget
  have hf : Continuous fun σ => (value d w σ - F (N := N) d w β p h σ)^2 :=
    ((continuous_value d w).sub (continuous_F d w β p h)).pow 2
  have he := Sign.integral_expectation β p h hf (G := fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [mul_one,second_eq] at he
  exact he.trans_le (integral_le_of_bound (bound_variance hd ha hb))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Conditional.Form
