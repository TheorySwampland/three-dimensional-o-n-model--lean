module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Wave
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Trigonometric polynomials with real coefficients on finitely many sites. The
double sum of a kernel against two such tables is an integral of its symbol, and the
mean square of a polynomial is the square sum of its coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse

open MeasureTheory Ward
open scoped ComplexConjugate

variable {K : Site → ℝ} {F : Momentum → ℂ}

/-- The trigonometric polynomial of a finite table of real coefficients. -/
def series (a : Site →₀ ℝ) (k : Momentum) : ℂ := a.sum fun x s => (s : ℂ) * wave x k

/-- The square sum of a finite table. -/
def mass (a : Site →₀ ℝ) : ℝ := a.sum fun _ s => s ^ 2

theorem mass_nonneg (a : Site →₀ ℝ) : 0 ≤ mass a := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_series (a : Site →₀ ℝ) : Continuous (series a) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_wave x)

theorem series_sub (a b : Site →₀ ℝ) (k : Momentum) :
    series (a - b) k = series a k - series b k :=
  Finsupp.sum_sub_index fun x s t => by rw [Complex.ofReal_sub, sub_mul]

/-- Translation of a table by one site multiplies the polynomial by a wave. -/
theorem series_shift (a : Site →₀ ℝ) (e : Site) (k : Momentum) :
    series (a.mapDomain (· + e)) k = wave e k * series a k := by
  rw [series, Finsupp.sum_mapDomain_index (fun x => by simp) fun x s t => by
    rw [Complex.ofReal_add, add_mul], series, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wave_add]
  ring

/-- Double sums of a kernel are integrals of the symbol. -/
theorem integral_series (h : Reads K F) (a b : Site →₀ ℝ) :
    (∫ k in zone, conj (series a k) * series b k * F k) = (2 * (Real.pi : ℂ)) ^ 3 *
      ((a.sum fun x s => b.sum fun y t => s * t * K (y - x) : ℝ) : ℂ) := by
  have he (k : Momentum) : conj (series a k) * series b k * F k = ∑ x ∈ a.support, ∑ y ∈ b.support,
      ((a x * b y : ℝ) : ℂ) * (wave (y - x) k * F k) := by
    rw [series, series, Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, conj_wave, Complex.conj_ofReal, sub_eq_neg_add, wave_add, Complex.ofReal_mul]
    ring
  have hi (x y : Site) : IntegrableOn (fun k =>
      ((a x * b y : ℝ) : ℂ) * (wave (y - x) k * F k)) zone :=
    (integrable_wave h.integrable (y - x)).const_mul _
  simp only [he]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => hi x y, Finsupp.sum,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun y _ => hi x y, Finsupp.sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  refine (congrArg _ (h.value (y - x))).trans ?_
  push_cast
  ring

/-- Parseval's identity for two finite tables. -/
theorem integral_series_one (a b : Site →₀ ℝ) :
    (∫ k in zone, conj (series a k) * series b k) =
      (2 * (Real.pi : ℂ)) ^ 3 * ((a.sum fun x s => s * b x : ℝ) : ℂ) := by
  have h := integral_series (reads_delta (d := 3)) a b
  simp only [mul_one] at h
  rw [h]
  refine congrArg (fun s : ℝ => (2 * (Real.pi : ℂ)) ^ 3 * (s : ℂ)) ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [sub_eq_zero, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum, Finset.sum_ite_eq' b.support x]
  split_ifs with hx
  · rfl
  · rw [Finsupp.notMem_support_iff.mp hx, mul_zero]

theorem integrableOn_series_sq (a : Site →₀ ℝ) {g : Momentum → ℝ} (hg : Continuous g) :
    IntegrableOn (fun k => ‖series a k‖ ^ 2 * g k) zone :=
  (((continuous_series a).norm.pow 2).mul hg).continuousOn.integrableOn_compact
    Vanish.isCompact_zone

theorem integral_series_sq (a : Site →₀ ℝ) :
    (∫ k in zone, ‖series a k‖ ^ 2) = (2 * Real.pi) ^ 3 * mass a := by
  have h := integral_series_one a a
  have he (k : Momentum) : conj (series a k) * series a k = ((‖series a k‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [he] at h
  rw [integral_complex_ofReal] at h
  have h2 : (a.sum fun x s => s * a x) = mass a :=
    Finset.sum_congr rfl fun x _ => (sq (a x)).symm
  rw [h2] at h
  exact_mod_cast h

/-- The increment of a table along one axis. -/
def increment (a : Site →₀ ℝ) (l : Fin 3) : Site →₀ ℝ := a.mapDomain (· + Pi.single l 1) - a

theorem norm_wave_sub_one_sq (l : Fin 3) (k : Momentum) :
    ‖wave (Pi.single l 1) k - 1‖ ^ 2 = 2 * (1 - Real.cos (k l)) := by
  have h := Vanish.wave_single_re l k
  have hn := norm_wave (Pi.single l 1) k
  have h1 : ‖wave (Pi.single l 1) k‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1 ⊢
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
  rw [← h]
  linear_combination h1

/-- Large momenta are controlled by the increments of the table. -/
theorem integral_series_cos (a : Site →₀ ℝ) (l : Fin 3) :
    (∫ k in zone, ‖series a k‖ ^ 2 * (1 - Real.cos (k l))) =
      (2 * Real.pi) ^ 3 * (mass (increment a l) / 2) := by
  have h := integral_series_sq (increment a l)
  have he (k : Momentum) : ‖series (increment a l) k‖ ^ 2 =
      2 * (‖series a k‖ ^ 2 * (1 - Real.cos (k l))) := by
    rw [increment, series_sub, series_shift, ← sub_one_mul, norm_mul, mul_pow,
      norm_wave_sub_one_sq]
    ring
  simp only [he] at h
  rw [integral_const_mul] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Joint.Transverse
end
