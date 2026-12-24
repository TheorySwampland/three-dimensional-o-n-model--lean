module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Moment
public import Mathlib.Topology.ContinuousMap.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp

/-! The largest value of a positive kernel and its cyclic integrals.
A cyclic integral with n+2 factors lies between the corresponding power of
the largest value and a fixed multiple of the power of order n, as used in
center-plane/tilt-cost.md, lines 60–79. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge

open MeasureTheory
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} [IsFiniteMeasure μ]

/-- The least constant in the bound of the quadratic form. -/
def top (μ : Measure Y) [IsFiniteMeasure μ] (K : C(Y × Y, ℂ)) : ℝ :=
  sInf {r | Bounded μ (op μ K) r}

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem moment_zero (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) (f : C(Y, ℂ)) :
    moment μ A f 0 = ∫ y, ‖f y‖^2 ∂μ := by
  change (dot μ f f).re = _
  rw [dot_self, Complex.ofReal_re]

omit [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem moment_one (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) (f : C(Y, ℂ)) :
    moment μ A f 1 = (dot μ f (A f)).re := by
  rw [moment, pow_one]

omit [CompactSpace Y] [R1Space Y] [BorelSpace Y] [SecondCountableTopology Y] [IsFiniteMeasure μ] in
theorem moment_zero_nonneg (A : C(Y, ℂ) →L[ℂ] C(Y, ℂ)) (f : C(Y, ℂ)) : 0 ≤ moment μ A f 0 := by
  rw [moment_zero]
  exact integral_nonneg fun _ => sq_nonneg _

omit [R1Space Y] [SecondCountableTopology Y] in
/-- Cauchy–Schwarz for real continuous functions. -/
theorem sq_integral_mul_le {f g : Y → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ y, f y * g y ∂μ)^2 ≤ (∫ y, f y^2 ∂μ) * ∫ y, g y^2 ∂μ := by
  let F : C(Y, ℂ) := ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp hf⟩
  let G : C(Y, ℂ) := ⟨fun y => (g y : ℂ), Complex.continuous_ofReal.comp hg⟩
  have h := (Positive.one μ).schwarz F G
  have he : dot μ F G = ((∫ y, f y * g y ∂μ : ℝ) : ℂ) := by
    rw [dot, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change conj (f y : ℂ) * (g y : ℂ) = ((f y * g y : ℝ) : ℂ)
    rw [Complex.conj_ofReal, Complex.ofReal_mul]
  change ‖dot μ F G‖^2 ≤ (dot μ F F).re * (dot μ G G).re at h
  rw [he, dot_self, dot_self, Complex.ofReal_re, Complex.ofReal_re, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at h
  simpa only [F, G, ContinuousMap.coe_mk, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

theorem bounded_norm (K : C(Y × Y, ℂ)) : Bounded μ (op μ K) (‖K‖ * μ.real Set.univ) := by
  refine ⟨by positivity, fun f => ?_⟩
  have hf : Continuous fun y => ‖f y‖ := f.continuous.norm
  have h1 (x : Y) : ‖op μ K f x‖ ≤ ‖K‖ * ∫ y, ‖f y‖ ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_of_continuous μ (hf.const_mul _))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _)
  have h2 : ‖dot μ f (op μ K f)‖ ≤ ‖K‖ * (∫ y, ‖f y‖ ∂μ)^2 := by
    have hh : ‖dot μ f (op μ K f)‖ ≤ ∫ x, ‖f x‖ * (‖K‖ * ∫ y, ‖f y‖ ∂μ) ∂μ := by
      refine norm_integral_le_of_norm_le (integrable_of_continuous μ (hf.mul continuous_const))
        (Filter.Eventually.of_forall fun x => ?_)
      rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left (h1 x) (norm_nonneg _)
    refine hh.trans_eq ?_
    rw [integral_mul_const]
    ring
  have h3 : (∫ y, ‖f y‖ ∂μ)^2 ≤ (∫ y, ‖f y‖^2 ∂μ) * μ.real Set.univ := by
    have := sq_integral_mul_le (μ := μ) hf (continuous_const (y := (1:ℝ)))
    simpa only [mul_one, one_pow, integral_const, smul_eq_mul] using this
  rw [moment_one, moment_zero]
  refine (Complex.re_le_norm _).trans (h2.trans ?_)
  rw [mul_assoc, mul_comm (μ.real _)]
  exact mul_le_mul_of_nonneg_left h3 (norm_nonneg _)

theorem top_le {K : C(Y × Y, ℂ)} {r : ℝ} (h : Bounded μ (op μ K) r) : top μ K ≤ r :=
  csInf_le ⟨0, fun _ h => h.1⟩ h

theorem top_nonneg (K : C(Y × Y, ℂ)) : 0 ≤ top μ K :=
  le_csInf ⟨_, bounded_norm K⟩ fun _ h => h.1

theorem bounded_top (K : C(Y × Y, ℂ)) : Bounded μ (op μ K) (top μ K) := by
  refine ⟨top_nonneg K, fun f => ?_⟩
  rcases (moment_zero_nonneg (μ := μ) (op μ K) f).eq_or_lt with he | hp
  · have h := (bounded_norm (μ := μ) K).2 f
    rw [← he, mul_zero] at h ⊢
    exact h
  · rw [← div_le_iff₀ hp]
    exact le_csInf ⟨_, bounded_norm K⟩ fun r hr => (div_le_iff₀ hp).mpr (hr.2 f)

/-- The columns of a kernel depend continuously on the index. -/
def columns (K : C(Y × Y, ℂ)) : C(Y, C(Y, ℂ)) :=
  (K.comp ⟨Prod.swap, continuous_swap⟩).curry

omit [CompactSpace Y] [R1Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y] in
theorem columns_apply (K : C(Y × Y, ℂ)) (y : Y) : columns K y = column K y := rfl

/-- The integral over a cycle with n+2 factors of the kernel. -/
def cycle (μ : Measure Y) [IsFiniteMeasure μ] (K : C(Y × Y, ℂ)) (n : ℕ) : ℝ :=
  ∫ y, moment μ (op μ K) (column K y) n ∂μ

theorem continuous_column_moment {K : C(Y × Y, ℂ)} (hK : Hermitian K) (n : ℕ) :
    Continuous fun y => moment μ (op μ K) (column K y) n := by
  have h : Continuous fun y => (op μ K) (((op μ K)^n) (columns K y)) :=
    (op μ K).continuous.comp (((op μ K)^n).continuous.comp (columns K).continuous)
  have he (y : Y) : moment μ (op μ K) (column K y) n =
      ((op μ K) (((op μ K)^n) (columns K y)) y).re := by
    rw [hK.op_eq_dot, columns_apply, moment]
  simp only [he]
  exact Complex.continuous_re.comp (h.eval continuous_id)

theorem cycle_le {K : C(Y × Y, ℂ)} (hK : Hermitian K) (h : Positive μ (op μ K)) {r : ℝ}
    (hr : Bounded μ (op μ K) r) (n : ℕ) : cycle μ K n ≤ r^n * cycle μ K 0 := by
  rw [cycle, cycle, ← integral_const_mul]
  exact integral_mono (integrable_of_continuous μ (continuous_column_moment hK n))
    (integrable_of_continuous μ ((continuous_column_moment hK 0).const_mul _))
    fun y => h.moment_le hr _ n

theorem moment_le_cycle {K : C(Y × Y, ℂ)} (hK : Hermitian K) (h : Positive μ (op μ K))
    (f : C(Y, ℂ)) (n : ℕ) :
    moment μ (op μ K) f (n+2) ≤ cycle μ K n * moment μ (op μ K) f 0 := by
  let A := op μ K
  let a := moment μ A f (n+2)
  let c := fun y => moment μ A (column K y) n
  have ha : 0 ≤ a := h.moment_nonneg f _
  have hc : Continuous c := continuous_column_moment hK n
  have hc0 (y : Y) : 0 ≤ c y := h.moment_nonneg _ _
  have hw (y : Y) : ‖A ((A^(n+1)) f) y‖ ≤ Real.sqrt (c y) * Real.sqrt a := by
    rw [← Real.sqrt_mul (hc0 y)]
    refine Real.le_sqrt_of_sq_le ?_
    have hs := (h.pow n).schwarz (column K y) (A f)
    have h1 : (A^(n+1)) f = (A^n) (A f) := by rw [pow_succ, mul_apply_eq_comp]
    have h2 : dot μ (A f) ((A^n) (A f)) = dot μ f ((A^(n+2)) f) := by
      rw [← h.symm, ← h1, ← mul_apply_eq_comp, ← pow_succ']
    rw [h2, ← h1, ← hK.op_eq_dot] at hs
    exact hs
  have h3 : a ≤ (∫ y, ‖f y‖ * Real.sqrt (c y) ∂μ) * Real.sqrt a := by
    rw [← integral_mul_const]
    have he : (A^(n+2)) f = A ((A^(n+1)) f) := by rw [pow_succ', mul_apply_eq_comp]
    have h4 : ‖dot μ f ((A^(n+2)) f)‖ ≤ ∫ y, ‖f y‖ * Real.sqrt (c y) * Real.sqrt a ∂μ := by
      rw [he]
      refine norm_integral_le_of_norm_le (integrable_of_continuous μ
        ((f.continuous.norm.mul hc.sqrt).mul continuous_const))
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_mul, RCLike.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hw y) (norm_nonneg _)
    exact (Complex.re_le_norm _).trans h4
  have h5 : (∫ y, ‖f y‖ * Real.sqrt (c y) ∂μ)^2 ≤ moment μ A f 0 * cycle μ K n := by
    have := sq_integral_mul_le (μ := μ) f.continuous.norm hc.sqrt
    simp only [Real.sq_sqrt (hc0 _), ← moment_zero (μ := μ) A] at this
    exact this
  change a ≤ _
  rcases ha.eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg (integral_nonneg hc0) (moment_zero_nonneg _ _)
  · refine le_of_mul_le_mul_right ?_ hp
    calc
      a * a = a^2 := (sq a).symm
      _ ≤ ((∫ y, ‖f y‖ * Real.sqrt (c y) ∂μ) * Real.sqrt a)^2 := pow_le_pow_left₀ ha h3 2
      _ = (∫ y, ‖f y‖ * Real.sqrt (c y) ∂μ)^2 * a := by rw [mul_pow, Real.sq_sqrt ha]
      _ ≤ moment μ A f 0 * cycle μ K n * a := mul_le_mul_of_nonneg_right h5 ha
      _ = cycle μ K n * moment μ A f 0 * a := by ring

theorem cycle_nonneg {K : C(Y × Y, ℂ)} (h : Positive μ (op μ K)) (n : ℕ) : 0 ≤ cycle μ K n :=
  integral_nonneg fun _ => h.moment_nonneg _ _

theorem top_pow_le_cycle {K : C(Y × Y, ℂ)} (hK : Hermitian K) (h : Positive μ (op μ K)) (n : ℕ) :
    (top μ K)^(n+2) ≤ cycle μ K n := by
  let r := (cycle μ K n)^((1:ℝ)/(n+2 : ℕ))
  have hc := cycle_nonneg h n
  have hr : 0 ≤ r := Real.rpow_nonneg hc _
  have hp : r^(n+2) = cycle μ K n := by
    unfold r
    rw [← Real.rpow_natCast, ← Real.rpow_mul hc, one_div,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hb : Bounded μ (op μ K) r := by
    refine ⟨hr, fun f => ?_⟩
    have h0 := moment_zero_nonneg (μ := μ) (op μ K) f
    refine le_of_pow_le_pow_left₀ (n := n+2) (by omega) (mul_nonneg hr h0) ?_
    calc
      (moment μ (op μ K) f 1)^(n+2) ≤
          moment μ (op μ K) f (n+2) * (moment μ (op μ K) f 0)^(n+1) := h.moment_pow_le f (n+1)
      _ ≤ cycle μ K n * moment μ (op μ K) f 0 * (moment μ (op μ K) f 0)^(n+1) :=
        mul_le_mul_of_nonneg_right (moment_le_cycle hK h f n) (pow_nonneg h0 _)
      _ = (r * moment μ (op μ K) f 0)^(n+2) := by rw [mul_pow, hp]; ring
  exact (pow_le_pow_left₀ (top_nonneg K) (top_le hb) _).trans_eq hp

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge
end
