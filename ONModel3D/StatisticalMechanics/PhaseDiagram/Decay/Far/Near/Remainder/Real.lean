module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Odd
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut.Sphere
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Two positive labels against a polynomial of the double labels of a planar model, as an
integral over one chain of the symmetric difference of the polynomial. The shift is the
weighted time of the chain, so nondecreasing polynomials give a nonnegative value,
arrival/remote.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder

open MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Duration.Cut

variable {I E : Type} [Fintype I] [Fintype E] (g : Bridge.Graph I E)
  {q s : I → ℝ} {a : I → ℝ≥0}

/-- The double labels at the squared radii `q` and the phases `z`. -/
def double (a : I → ℝ≥0) (q : I → ℝ) (z : I → Circle) : ℝ :=
  2 * ∑ x, (a x : ℝ) * (q x * ((z x : ℂ) ^ 2).re)

/-- The largest value of the double labels. -/
def total (a : I → ℝ≥0) (q : I → ℝ) : ℝ := 2 * ∑ x, (a x : ℝ) * q x

/-- The coordinates at given squared radii. -/
abbrev place (q : I → ℝ) (z : I → Circle) (x : I) : ℂ := (Real.sqrt (q x) : ℂ) * (z x : ℂ)

theorem planar_twins (hq : 0 ≤ q) (z : I → Circle) :
    planar (place q z) (twins a) = (double a q z : ℂ) := by
  have hr (x : I) : place q z x * place q z x = (q x : ℂ) * (z x : ℂ) ^ 2 := by
    have h : ((Real.sqrt (q x) : ℝ) : ℂ) * (Real.sqrt (q x) : ℝ) = (q x : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq x)]
    rw [← h]
    ring
  have hal (c : ℝ≥0) : algebraMap ℝ≥0 ℂ c = ((c : ℝ) : ℂ) := rfl
  have h1 : planar (place q z) (plus a) = ∑ x, (a x : ℂ) * ((q x : ℂ) * (z x : ℂ) ^ 2) := by
    rw [plus, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, ← hr]
    simp [planar, hal]
  have h2 : planar (place q z) (minus a) = conj (planar (place q z) (plus a)) := by
    rw [plus, minus, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [planar, hal]
  rw [twins, map_add, h2, Complex.add_conj, h1, double, Complex.re_sum]
  refine congrArg (fun t : ℝ => ((2 * t : ℝ) : ℂ)) (Finset.sum_congr rfl fun x _ => ?_)
  rw [show (a x : ℂ) = ((a x : ℝ) : ℂ) from rfl, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

theorem abs_double_le (hq : 0 ≤ q) (z : I → Circle) : |double a q z| ≤ total a q := by
  rw [double, total, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun x _ => ?_)) zero_le_two
  rw [abs_mul, abs_mul, abs_of_nonneg (a x).coe_nonneg, abs_of_nonneg (hq x)]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hq x) ?_) (a x).coe_nonneg
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_pow, Circle.norm_coe, one_pow]

theorem elapsed_real (hs : s ≤ q) : 2 * (Duration.Cut.elapsed a q s).toReal = total a q - total a s := by
  rw [Duration.Cut.elapsed, Marks.lag, ENNReal.toReal_sum fun x _ =>
    ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, total, total, ← mul_sub,
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hs x)), ENNReal.coe_toReal,
    mul_sub]

theorem continuous_double (a : I → ℝ≥0) (q : I → ℝ) : Continuous (double a q) := by
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_const.mul (Complex.continuous_re.comp ?_)))
  exact (continuous_subtypeVal.comp (continuous_apply x)).pow 2

/-- The weight of the phases. -/
abbrev weigh (q : I → ℝ) (z : I → Circle) : ℝ := XY.angleWeight g.charge (g.weaken q) 1 z

omit [Fintype I] in
theorem weigh_nonneg (q : I → ℝ) (z : I → Circle) : 0 ≤ weigh g q z := (Real.exp_pos _).le

theorem integrable_phase {F : (I → Circle) → ℝ} (hF : Continuous F) (q : I → ℝ) :
    Integrable (fun z => F z * weigh g q z) (XY.product I) :=
  (hF.mul (XY.continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem value_power (hs : 0 ≤ s) (n : ℕ) :
    (value g (twins a ^ n) s).toReal = ∫ z, double a s z ^ n * weigh g s z ∂XY.product I := by
  rw [← integral_planar]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [map_pow, show planar (fun x => (Real.sqrt (s x) : ℂ) * (z x : ℂ)) (twins a) = _ from
    planar_twins hs z, ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The odd part of a binomial. -/
theorem odd_binomial (y L : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then (n.choose k : ℝ) else 0) *
      (L ^ k * y ^ (n - k)) = ((y + L) ^ n - (y - L) ^ n) / 2 := by
  rw [add_comm y L, sub_eq_neg_add y L, add_pow, add_pow, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [ite_eq_right (by omega), Even.neg_pow (Nat.even_iff.mpr h)]
    ring
  · rw [ite_eq_left h, Odd.neg_pow (Nat.odd_iff.mpr h)]
    ring

/-- The symmetric difference of a function over the phases at the radii `s`. -/
def spreadAt (a : I → ℝ≥0) (q s : I → ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ z, (h (double a s z + (total a q - total a s)) - h (double a s z - (total a q - total a s))) /
    2 * weigh g s z ∂XY.product I

variable [DecidableEq I]

/-- The reading of a chain for one power. -/
def odd (a : I → ℝ≥0) (q : I → ℝ) (n : ℕ) : Reading I := fun s =>
  ∑ k ∈ Finset.range (n + 1), (if k % 2 = 1 then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) *
    (Duration.Cut.elapsed a q s ^ k * value g (twins a ^ (n - k)) s)

omit [DecidableEq I] in
theorem measurable_odd (a : I → ℝ≥0) (q : I → ℝ) (n : ℕ) : Measurable (odd g a q n) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    (((measurable_elapsed a q).pow_const _).mul (measurable_value g _)).const_mul _

omit [DecidableEq I] in
theorem odd_real (hs : 0 ≤ s) (hq : s ≤ q) (n : ℕ) :
    odd g a q n s ≠ ⊤ ∧ (odd g a q n s).toReal = spreadAt g a q s fun x => x ^ n := by
  have hc (k : ℕ) : (if k % 2 = 1 then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) ≠ ⊤ := by
    split_ifs
    exacts [ENNReal.natCast_ne_top _, ENNReal.zero_ne_top]
  have ht (k : ℕ) : (if k % 2 = 1 then ((2 ^ k * n.choose k : ℕ) : ℝ≥0∞) else 0) *
      (Duration.Cut.elapsed a q s ^ k * value g (twins a ^ (n - k)) s) ≠ ⊤ :=
    ENNReal.mul_ne_top (hc k) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (elapsed_ne_top a q s)) (value_ne_top g _ s))
  refine ⟨ENNReal.sum_ne_top.mpr fun k _ => ht k, ?_⟩
  rw [odd, ENNReal.toReal_sum fun k _ => ht k, spreadAt]
  simp only [← odd_binomial, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    refine integrable_phase g ?_ s
    exact continuous_const.mul (continuous_const.mul ((continuous_double a s).pow _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, value_power g hs]
  have h1 (z : I → Circle) : (if k % 2 = 1 then (n.choose k : ℝ) else 0) *
      ((total a q - total a s) ^ k * double a s z ^ (n - k)) * weigh g s z =
      ((if k % 2 = 1 then (n.choose k : ℝ) else 0) * (total a q - total a s) ^ k) *
        (double a s z ^ (n - k) * weigh g s z) := by ring
  simp only [h1]
  rw [integral_const_mul, ← elapsed_real hq, ← mul_assoc]
  congr 1
  split_ifs
  · rw [ENNReal.toReal_natCast]
    push_cast
    ring
  · simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Remainder
end
