module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The weight of a pendant projection at a lattice spin is a power series in the squared
length of the planar part of this spin. Its partial sums are used as smooth readings
of the coordinates outside the empty axis, research/critical-state/work/moderate.md,
section 1, item 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare

open LeeYang MeasureTheory PhaseDiagram Filter
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace Topology ComplexConjugate

/-- The even moments of the first coordinate on the circle. -/
def arc (k : ℕ) : ℝ := ∫ x, XY.re x ^ (2 * k) ∂XY.uniform

theorem circle_integrable {f : Circle → ℝ} (hf : Continuous f) : Integrable f XY.uniform :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem abs_re_le_one (x : Circle) : |XY.re x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe x)

theorem arc_nonneg (k : ℕ) : 0 ≤ arc k :=
  integral_nonneg fun _ => (even_two_mul k).pow_nonneg _

theorem arc_le_one (k : ℕ) : arc k ≤ 1 := by
  refine (integral_mono (circle_integrable (XY.continuous_re.pow _)) (integrable_const 1)
    fun x => ?_).trans_eq (by simp)
  change XY.re x ^ (2 * k) ≤ 1
  rw [pow_mul, ← sq_abs]
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_re_le_one x))

/-- The coefficients of the series at the radius `r`. -/
def weightCoeff (r : ℝ) (k : ℕ) : ℝ := arc k * r ^ (2 * k) / (2 * k).factorial

/-- The partial sums as polynomials in the squared planar length. -/
def partialSum (r : ℝ) (n : ℕ) (w : ℝ) : ℝ := ∑ k ∈ Finset.range n, weightCoeff r k * w ^ k

def partialSlope (r : ℝ) (n : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, weightCoeff r k * (k * w ^ (k - 1))

theorem hasDerivAt_partialSum (r : ℝ) (n : ℕ) (w : ℝ) :
    HasDerivAt (partialSum r n) (partialSlope r n w) w :=
  HasDerivAt.fun_sum fun k _ => (hasDerivAt_pow k w).const_mul _

theorem weightCoeff_nonneg (r : ℝ) (k : ℕ) : 0 ≤ weightCoeff r k :=
  div_nonneg (mul_nonneg (arc_nonneg k) ((even_two_mul k).pow_nonneg _)) (Nat.cast_nonneg _)

theorem factorial_double (k : ℕ) : k * k.factorial ≤ (2 * k).factorial := by
  cases k with
  | zero => simp
  | succ k =>
    calc (k + 1) * (k + 1).factorial ≤ (k + 1 + 1) * (k + 1).factorial :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ = (k + 1 + 1).factorial := (Nat.factorial_succ _).symm
      _ ≤ _ := Nat.factorial_le (by omega)

variable {r w : ℝ}

theorem weightCoeff_le (h0 : 0 ≤ r) (h1 : r ≤ 1) (k : ℕ) :
    weightCoeff r k ≤ 1 / k.factorial ∧ weightCoeff r k * k ≤ 1 / k.factorial := by
  have hf : (0:ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hg : (0:ℝ) < (2 * k).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : weightCoeff r k ≤ 1 / (2 * k).factorial :=
    div_le_div_of_nonneg_right ((mul_le_of_le_one_right (arc_nonneg k) (pow_le_one₀ h0 h1)).trans (arc_le_one k))
      hg.le
  refine ⟨h2.trans (one_div_le_one_div_of_le hf (Nat.cast_le.mpr (Nat.factorial_le (by omega)))),
    (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg k)).trans ?_⟩
  rw [one_div_mul_eq_div, div_le_div_iff₀ hg hf, one_mul]
  exact_mod_cast factorial_double k

theorem sum_factorial_le (n : ℕ) : ∑ k ∈ Finset.range n, (1:ℝ) / k.factorial ≤ Real.exp 1 := by
  simpa only [one_pow] using Real.sum_le_exp_of_nonneg zero_le_one n

theorem abs_partialSum_le (h0 : 0 ≤ r) (h1 : r ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    |partialSum r n w| ≤ Real.exp 1 := by
  rw [partialSum, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (weightCoeff_nonneg r k)
    (pow_nonneg hw k))]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_factorial_le n)
  exact (mul_le_of_le_one_right (weightCoeff_nonneg r k) (pow_le_one₀ hw hw1)).trans
    (weightCoeff_le h0 h1 k).1

theorem abs_partialSlope_le (h0 : 0 ≤ r) (h1 : r ≤ 1) (hw : 0 ≤ w) (hw1 : w ≤ 1) (n : ℕ) :
    |partialSlope r n w| ≤ Real.exp 1 := by
  rw [partialSlope, abs_of_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (weightCoeff_nonneg r k)
    (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hw _)))]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_factorial_le n)
  rw [← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg (weightCoeff_nonneg r k) (Nat.cast_nonneg k))
    (pow_le_one₀ hw hw1)).trans (weightCoeff_le h0 h1 k).2

/-- A rotation of the circle removes the phase. -/
theorem integral_phase (c : ℂ) (φ : ℝ → ℝ) :
    ∫ x : Circle, φ (c * conj (x : ℂ)).re ∂XY.uniform = ∫ x, φ (‖c‖ * XY.re x) ∂XY.uniform := by
  by_cases hc : c = 0
  · simp [hc]
  let u : Circle := ⟨c / (‖c‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hc)])⟩
  rw [← integral_mul_left_eq_self _ u]
  refine integral_congr_ae (ae_of_all _ fun x => congrArg φ ?_)
  have hn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)
  have h1 : c * conj ((u * x : Circle) : ℂ) = (‖c‖ : ℂ) * conj (x : ℂ) := by
    change c * conj (c / (‖c‖ : ℂ) * (x : ℂ)) = _
    rw [map_mul, map_div₀, Complex.conj_ofReal, ← mul_assoc, ← mul_div_assoc, Complex.mul_conj',
      sq, mul_div_assoc, div_self hn, mul_one]
  change (c * conj ((u * x : Circle) : ℂ)).re = _
  rw [h1, Complex.re_ofReal_mul, Complex.conj_re]
  rfl

theorem integral_exp_re (t : ℝ) :
    ∫ x, Real.exp (t * XY.re x) ∂XY.uniform = ∫ x, Real.cosh (t * XY.re x) ∂XY.uniform := by
  have hc (t : ℝ) : Continuous fun x => Real.exp (t * XY.re x) :=
    (continuous_const.mul XY.continuous_re).rexp
  have h1 := integral_phase (-(t:ℂ)) Real.exp
  have h2 := integral_phase (t:ℂ) Real.exp
  rw [norm_neg, ← h2] at h1
  have h3 (x : Circle) (t : ℝ) : ((t:ℂ) * conj (x : ℂ)).re = t * XY.re x := by
    rw [Complex.re_ofReal_mul, Complex.conj_re]
    rfl
  simp only [h3, ← Complex.ofReal_neg] at h1
  have h4 := integral_add (circle_integrable (hc t)) (circle_integrable (hc (-t)))
  rw [h1] at h4
  simp only [Real.cosh_eq, neg_mul, integral_div] at h4 ⊢
  rw [h4]
  ring

/-- The partial sums converge to the angular average. -/
theorem tendsto_partialSum (r ρ : ℝ) : Tendsto (fun n => partialSum r n (ρ ^ 2)) atTop
    (𝓝 (∫ x, Real.exp (r * (ρ * XY.re x)) ∂XY.uniform)) := by
  simp only [← mul_assoc]
  rw [integral_exp_re]
  have h1 (n : ℕ) : partialSum r n (ρ ^ 2) = ∫ x, ∑ k ∈ Finset.range n,
      (r * ρ * XY.re x) ^ (2 * k) / (2 * k).factorial ∂XY.uniform := by
    rw [integral_finsetSum (f := fun (k : ℕ) (x : Circle) => (r * ρ * XY.re x) ^ (2 * k) / ((2 * k).factorial : ℝ)) _
      fun k _ => circle_integrable
      (((continuous_const.mul XY.continuous_re).pow _).div_const _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_pow, integral_div, integral_const_mul]
    rw [weightCoeff, arc, pow_mul ρ]
    ring
  simp only [h1]
  refine tendsto_integral_of_dominated_convergence (fun x => Real.cosh (r * ρ * XY.re x))
    (fun n => (continuous_finsetSum _ fun k _ =>
      ((continuous_const.mul XY.continuous_re).pow _).div_const _).aestronglyMeasurable)
    (circle_integrable (Real.continuous_cosh.comp (continuous_const.mul XY.continuous_re)))
    (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (Real.hasSum_cosh _).tendsto_sum_nat)
  have h0 (k : ℕ) : 0 ≤ (r * ρ * XY.re x) ^ (2 * k) / (2 * k).factorial :=
    div_nonneg ((even_two_mul k).pow_nonneg _) (Nat.cast_nonneg _)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => h0 k)]
  exact sum_le_hasSum _ (fun k _ => h0 k) (Real.hasSum_cosh _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare
end
