module

public import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp

/-! The pair of opposite fields in continuity/sphere.md, lines 39–46.
Each normalized tilted moment has absolute value at most one, giving
a uniform bound on the third derivative of the logarithm. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory ProbabilityTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem abs_third_cgf_le {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hi : ∀ t, t ∈ interior (integrableExpSet Y μ)) (hM : ∀ x, |Y x| ≤ 1) (t : ℝ) :
    |iteratedDeriv 3 (cgf Y μ) t| ≤ 6 := by
  let M (n : ℕ) (s : ℝ) := ∫ x, (Y x)^n * Real.exp (s * Y x) ∂μ
  let m (n : ℕ) (s : ℝ) := M n s / mgf Y μ s
  have hint : Integrable (fun x => Real.exp (t * Y x)) μ :=
    interior_subset (s := integrableExpSet Y μ) (hi t)
  have hz := mgf_pos hint
  have hb (n : ℕ) : |m n t| ≤ 1 := by
    rw [show m n t = M n t / mgf Y μ t from rfl,abs_div,abs_of_pos hz,div_le_iff₀ hz,
      one_mul,← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le
      (pow_le_one₀ (abs_nonneg _) (hM x))
  have hd (n : ℕ) : HasDerivAt (m n) (m (n+1) t - m n t * m 1 t) t := by
    have hg : HasDerivAt (mgf Y μ) (M 1 t) t := by
      simpa only [M,pow_one] using hasDerivAt_mgf (hi t)
    have hf : HasDerivAt (M n) (M (n+1) t) t :=
      hasDerivAt_integral_pow_mul_exp_real (hi t) n
    have he : m (n+1) t - m n t * m 1 t =
        (M (n+1) t * mgf Y μ t - M n t * M 1 t) / (mgf Y μ t)^2 := by
      dsimp only [m]
      field_simp
    rw [he]
    exact hf.fun_div hg hz.ne'
  have hdb (n : ℕ) : |m (n+1) t - m n t * m 1 t| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add (hb _) (mul_le_mul (hb n) (hb 1) (abs_nonneg _) zero_le_one)).trans_eq
      (by norm_num)
  have he : iteratedDeriv 2 (cgf Y μ) = m 2 - m 1 * m 1 := by
    funext s
    simp only [iteratedDeriv_two_cgf (hi s),deriv_cgf (hi s),Pi.sub_apply,Pi.mul_apply,
      m,M,pow_one,sq]
  rw [iteratedDeriv_succ,he,((hd 2).sub ((hd 1).mul (hd 1))).deriv]
  refine (abs_sub _ _).trans ((add_le_add (d := 2 * 1 + 1 * 2) (hdb 2)
    ((abs_add_le _ _).trans ?_)).trans_eq ?_)
  · rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (hdb 1) (hb 1) (abs_nonneg _) (by norm_num))
      (mul_le_mul (hb 1) (hdb 1) (abs_nonneg _) zero_le_one)
  · norm_num

private theorem abs_second_remainder {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g)
    (hC : ∀ t, |iteratedDeriv 3 g t| ≤ 6) (h0 : g 0 = 0) {s : ℝ} (hs : s ≠ 0) :
    |g s - (s * deriv g 0 + s^2 / 2 * iteratedDeriv 2 g 0)| ≤ |s|^3 := by
  have hd (n : ℕ) (hn : n ≤ 3) :
      iteratedDerivWithin n g (Set.uIcc 0 s) 0 = iteratedDeriv n g 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hs.symm)
      (hg.of_le (by exact_mod_cast hn)).contDiffAt Set.left_mem_uIcc
  have hp : taylorWithinEval g 2 (Set.uIcc 0 s) 0 s =
      s * deriv g 0 + s^2 / 2 * iteratedDeriv 2 g 0 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,
      hd 1 (by decide),hd 2 (by decide),iteratedDeriv_one,h0]
    norm_num only [Nat.factorial,sub_zero,smul_eq_mul]
    ring
  obtain ⟨u,_,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hs.symm hg.contDiffOn
  rw [← hp,he,abs_div,abs_mul,abs_pow]
  norm_num [Nat.factorial]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 6),mul_comm _ (6 : ℝ)]
  exact mul_le_mul_of_nonneg_right (hC u) (by positivity)

theorem abs_symmetric_field_sub_variance_le (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hf : Measurable Y) {t : ℝ} (hM : ∀ x, |Y x| ≤ 1) (ht : 0 < t) :
    |(Real.log (∫ x, Real.exp (t * Y x) ∂μ) + Real.log (∫ x, Real.exp (-t * Y x) ∂μ)) / t^2 -
      ((∫ x, (Y x)^2 ∂μ) - (∫ x, Y x ∂μ)^2)| ≤ 2 * t := by
  have hi (s : ℝ) : s ∈ interior (integrableExpSet Y μ) := by
    have h : integrableExpSet Y μ = Set.univ := by
      refine Set.eq_univ_of_forall fun r => ?_
      exact integrable_exp_mul_of_mem_Icc (t := r) hf.aemeasurable
        (Eventually.of_forall fun x => abs_le.mp (hM x))
    rw [h,interior_univ]
    exact Set.mem_univ _
  have hc : ContDiff ℝ 3 (cgf Y μ) :=
    contDiff_iff_contDiffAt.mpr fun s => (analyticAt_cgf (hi s)).contDiffAt
  have hd : iteratedDeriv 2 (cgf Y μ) 0 = (∫ x, (Y x)^2 ∂μ) - (∫ x, Y x ∂μ)^2 := by
    rw [iteratedDeriv_two_cgf (hi 0),deriv_cgf_zero (hi 0)]
    simp
  let g := cgf Y μ
  let P (s : ℝ) := s * deriv g 0 + s^2 / 2 * iteratedDeriv 2 g 0
  have hb (s : ℝ) (hs : s ≠ 0) : |g s - P s| ≤ |s|^3 :=
    abs_second_remainder hc (abs_third_cgf_le hi hM) cgf_zero hs
  rw [← hd]
  change |(g t + g (-t)) / t^2 - iteratedDeriv 2 g 0| ≤ 2 * t
  have hp : g t + g (-t) - t^2 * iteratedDeriv 2 g 0 =
      (g t - P t) + (g (-t) - P (-t)) := by
    dsimp only [P]
    ring
  rw [div_sub' (sq_pos_of_pos ht).ne',hp,abs_div,abs_of_pos (sq_pos_of_pos ht),
    div_le_iff₀ (sq_pos_of_pos ht)]
  refine (abs_add_le _ _).trans
    ((add_le_add (hb t ht.ne') (hb (-t) (neg_ne_zero.mpr ht.ne'))).trans_eq ?_)
  rw [abs_neg,abs_of_pos ht]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
