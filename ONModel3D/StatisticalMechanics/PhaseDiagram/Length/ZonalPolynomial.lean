module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Ring

/-! Coordinate expansion of the averaged harmonic power,
continuity/sphere.md, lines 76–80 and embedding/charge-axis.md, line 59.
Taking real parts kills every odd transverse power before averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory Polynomial

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (Z : Ω → ℝ)

def zonalPolynomial (l : ℕ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (l+1),
    C ((Complex.I^k).re * (l.choose k : ℝ) * ∫ x, (Z x)^k ∂μ) *
      ((1 - X^2)^(k/2) * X^(l-k))

theorem natDegree_zonalPolynomial_le (l : ℕ) : (zonalPolynomial μ Z l).natDegree ≤ l := by
  have hq : (1 - X^2 : Polynomial ℝ).natDegree ≤ 2 := by
    exact (natDegree_sub_le _ _).trans (by simp)
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  refine (add_le_add (natDegree_pow_le_of_le (k/2) hq) (natDegree_X_pow_le (l-k))).trans ?_
  rw [Finset.mem_range] at hk
  omega

private theorem real_I_pow_sqrt (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (Complex.I^k).re * Real.sqrt r ^ k = (Complex.I^k).re * r^(k/2) := by
  by_cases he : k % 2 = 0
  · have hs : Real.sqrt r ^ k = r^(k/2) := by
      nth_rw 1 [show k = 2 * (k/2) by omega]
      rw [pow_mul,Real.sq_sqrt hr]
    rw [hs]
  · have hz : (Complex.I^k).re = 0 := by
      rw [Complex.I_pow_eq_pow_mod]
      have hk : k % 4 = 1 ∨ k % 4 = 3 := by omega
      rcases hk with hk | hk <;> simp [hk,Complex.I_pow_three]
    rw [hz,zero_mul,zero_mul]

variable [IsProbabilityMeasure μ]

theorem eval_zonalPolynomial (hZ : Measurable Z) (hB : ∀ x, |Z x| ≤ 1)
    (l : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (zonalPolynomial μ Z l).eval t =
      ∫ x, (((t : ℂ) + Complex.I * ↑(Real.sqrt (1-t^2) * Z x))^l).re ∂μ := by
  have hr : 0 ≤ 1 - t^2 := by
    rw [sub_nonneg,← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ht)
  let w (k : ℕ) := (Complex.I^k).re * (1-t^2)^(k/2) * t^(l-k) * (l.choose k : ℝ)
  have h (x : Ω) : (((t : ℂ) + Complex.I * ↑(Real.sqrt (1-t^2) * Z x))^l).re =
      ∑ k ∈ Finset.range (l+1), w k * (Z x)^k := by
    rw [add_comm,add_pow,Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow,← Complex.ofReal_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,
      Complex.re_mul_ofReal,Complex.re_mul_ofReal,Complex.re_mul_ofReal,mul_pow,
      ← mul_assoc,real_I_pow_sqrt k hr]
    unfold w
    ring
  have hi (k : ℕ) : Integrable (fun x => (Z x)^k) μ := by
    refine Integrable.of_bound (hZ.pow_const k).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hB x)
  simp_rw [h]
  rw [integral_finsetSum _ (fun k _ => (hi k).const_mul (w k)),zonalPolynomial,eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one,integral_const_mul,w]
  ring

theorem eval_zonalPolynomial_one (l : ℕ) : (zonalPolynomial μ Z l).eval 1 = 1 := by
  rw [zonalPolynomial,eval_finsetSum,Finset.sum_eq_single_of_mem 0 (by simp)]
  · simp
  intro k _ hk
  by_cases hk' : k = 1
  · simp [hk']
  · simp [zero_pow (show k / 2 ≠ 0 by omega)]

theorem eval_zonalPolynomial_two (t : ℝ) :
    (zonalPolynomial μ Z 2).eval t = t^2 - (1-t^2) * (∫ x, (Z x)^2 ∂μ) := by
  norm_num [zonalPolynomial,eval_finsetSum,Finset.sum_range_succ,Complex.I_sq]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
