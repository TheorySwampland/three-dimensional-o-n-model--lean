module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Log-convex interpolation of spectral moments and the symmetric
secant estimate in ising-ii/prism/layer.md, lines 43–59, and
sampling.md, lines 18–30 and 102–112. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum

open MeasureTheory

variable (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] {m : ℕ → ℝ}

/-- Apply weighted AM–GM to the two normalized integrands. Nonnegative
exponents allow a spectral atom at zero and either interpolation endpoint. -/
theorem moment_interpolate (hm : ∀ n, m n = ∫ y, y.val ^ n ∂μ) (hp : ∀ n, 0 < m n)
    (a b : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, y.val ^ ((a : ℝ) * (1 - t) + (b : ℝ) * t) ∂μ) ≤
      m a ^ (1 - t) * m b ^ t := by
  let U (n : ℕ) (y : Set.Icc (0 : ℝ) 1) := y.val ^ n / m n
  have hi (n : ℕ) : Integrable (U n) μ :=
    ((continuous_subtypeVal.pow n).div_const (m n)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (n : ℕ) : (∫ y, U n y ∂μ) = 1 := by
    unfold U
    rw [integral_div, ← hm, div_self (hp n).ne']
  have hn (n : ℕ) (y : Set.Icc (0 : ℝ) 1) : 0 ≤ U n y :=
    div_nonneg (pow_nonneg y.property.1 _) (hp n).le
  have h₀ := ht.1
  have h₁ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  let A := m a ^ (1 - t) * m b ^ t
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos (hp a) _) (Real.rpow_pos_of_pos (hp b) _)
  calc
    _ ≤ ∫ y, A * ((1 - t) * U a y + t * U b y) ∂μ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun y => Real.rpow_nonneg y.property.1 _)
        ((((hi a).const_mul (1 - t)).add ((hi b).const_mul t)).const_mul A) ?_
      filter_upwards with y
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.geom_mean_le_arith_mean2_weighted h₁ h₀ (hn a y) (hn b y) (sub_add_cancel 1 t))
        hA.le)
      apply le_of_eq
      simp only [U]
      rw [Real.rpow_add_of_nonneg y.property.1 (mul_nonneg (Nat.cast_nonneg _) h₁)
          (mul_nonneg (Nat.cast_nonneg _) h₀),
        Real.rpow_natCast_mul y.property.1, Real.rpow_natCast_mul y.property.1,
        Real.div_rpow (pow_nonneg y.property.1 _) (hp a).le,
        Real.div_rpow (pow_nonneg y.property.1 _) (hp b).le,
        div_mul_div_comm, mul_div_cancel₀ _ hA.ne']
    _ = _ := by
      rw [integral_const_mul, integral_add ((hi a).const_mul _) ((hi b).const_mul _),
        integral_const_mul, integral_const_mul, he, he, mul_one, mul_one,
        sub_add_cancel, mul_one]

theorem moment_product_le (hm : ∀ n, m n = ∫ y, y.val ^ n ∂μ) (hp : ∀ n, 0 < m n)
    {L r : ℕ} (hr : 0 < r) (hrL : r < L) {x : ℝ} (hx : |x| ≤ r) :
    (∫ y, y.val ^ ((2 : ℝ) * L + 2 * x) ∂μ) * (∫ y, y.val ^ ((2 : ℝ) * L - 2 * x) ∂μ) ≤
      m (2*L)^2 * Real.exp ((Real.log (m (2*L+2*r)) + Real.log (m (2*L-2*r)) -
        2 * Real.log (m (2*L))) * (|x| / r)) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let t := |x| / r
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hr'.le, (div_le_one hr').mpr hx⟩
  have htr : t * r = |x| := div_mul_cancel₀ _ hr'.ne'
  have h₁ := moment_interpolate μ hm hp (2*L) (2*L+2*r) ht
  have h₂ := moment_interpolate μ hm hp (2*L) (2*L-2*r) ht
  have hu : ((2*L : ℕ) : ℝ) * (1-t) + ((2*L+2*r : ℕ) : ℝ) * t =
      2 * L + 2 * |x| := by
    push_cast
    linarith only [htr]
  have hv : ((2*L : ℕ) : ℝ) * (1-t) + ((2*L-2*r : ℕ) : ℝ) * t =
      2 * L - 2 * |x| := by
    rw [Nat.cast_sub (by omega : 2*r ≤ 2*L)]
    push_cast
    linarith only [htr]
  rw [hu] at h₁
  rw [hv] at h₂
  have h₃ := mul_le_mul h₁ h₂
    (integral_nonneg fun y => Real.rpow_nonneg y.property.1 _)
    (mul_nonneg (Real.rpow_nonneg (hp _).le _) (Real.rpow_nonneg (hp _).le _))
  refine le_trans (le_of_eq ?_) (h₃.trans_eq ?_)
  · rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  · have hsq : m (2*L)^2 = Real.exp (2 * Real.log (m (2*L))) := by
      rw [two_mul (Real.log _), Real.exp_add, Real.exp_log (hp _), sq]
    rw [hsq]
    simp only [Real.rpow_def_of_pos (hp _), ← Real.exp_add]
    unfold t
    congr 1
    ring

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Spectrum
end
