module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Positive
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Moment
public import ONModel3D.StatisticalMechanics.LeeYang.ExpIntegral

/-! Passing from doubled moments of a signed list to a pair of independent
copies, centerstep/repeat.md. The imaginary part of a moment contributes a
nonnegative square on the two-copy side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open MeasureTheory
open LayerBridge.Capacity (exchange continuous_exchange)
open LeeYang (mean hasSum_exp_integral)
open Large.Angle (graphLaw graphLaw_probability mean_eq_integral)
open PhaseDiagram.Decay.Product.Swap (point point_nonneg value_point)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate

variable {I : Type*} {n : ℕ}

def signed (Z : I → ℂ) (p : I × Bool) : ℂ := if p.2 then Z p.1 else conj (Z p.1)

def word (Z : I → ℂ) (p : Fin n → I × Bool) : ℂ := ∏ k, signed Z (p k)

theorem word_pow (Z : I → ℂ) (p : Fin n → I × Bool) (m : ℕ) :
    word (fun x => Z x ^ m) p = word Z p ^ m := by
  rw [word, word, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [signed]
  split <;> simp

theorem word_cross (Z W : I → ℂ) (p : Fin n → I × Bool) :
    word (fun x => Z x ^ 2 * conj (W x ^ 2)) p = word Z p ^ 2 * conj (word W p ^ 2) := by
  rw [← word_pow, ← word_pow, word, word, word, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [signed]
  split <;> simp

variable [Fintype I]

theorem sum_re_pow (Z : I → ℂ) (n : ℕ) :
    (2 * ∑ x, (Z x).re) ^ n = ∑ p : Fin n → I × Bool, (word Z p).re := by
  have h : ((2 * ∑ x, (Z x).re : ℝ) : ℂ) = ∑ p, signed Z p := by
    rw [Fintype.sum_prod_type, Finset.mul_sum, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => by
      rw [Fintype.sum_bool]
      exact (Complex.add_conj (Z x)).symm
  rw [← Complex.ofReal_re ((2 * ∑ x, (Z x).re) ^ n), Complex.ofReal_pow, h, Fintype.sum_pow,
    Complex.re_sum]
  rfl

variable {E : Type*} [Fintype E] {N : ℕ+} {u v : E → I} {J : E → ℝ} {i j : Fin N}

/-- The doubled labels of a product of second harmonics are fourth harmonics. -/
theorem word_fourth [Nonempty I] (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (p : Fin n → I × Bool) :
    let H := exchange (N := N) u v J
    let F (σ : I → Spin N) := word (fun x => coord i j (σ x)) p
    0 ≤ mean H (fun σ => ((F σ) ^ 4).re) ∧
      mean H (fun σ => ((F σ) ^ 4).re) ≤
        256 ^ n * mean H (fun σ => ((F σ) ^ 2).re) ^ 2 := by
  classical
  let K := (Finset.univ : Finset (Fin n)).toList
  let w := fun k => point (p k).1
  let s := fun k => (p k).2
  have he (σ : I → Spin N) : (K.map (label i j w s σ)).prod =
      word (fun x => coord i j (σ x)) p := by
    rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, word]
    exact Finset.prod_congr rfl fun k _ => by simp only [label, w, s, value_point, signed]
  have h := label_double (u := u) (v := v) hij hJ (w := w) (fun k => point_nonneg _) s (K ++ K)
  have hl : K.length = n := by simp [K]
  have h4 (z : ℂ) : (z ^ 2) ^ 2 = z ^ 4 := by ring
  have h16 : (16 : ℝ) ^ (n + n) = 256 ^ n := by
    rw [← two_mul, pow_mul, show (16 : ℝ) ^ 2 = 256 by norm_num]
  simpa only [List.map_append, List.prod_append, List.length_append, hl, he,
    ← sq, h4, h16] using h

section Integral

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

theorem exp_series (μ : Measure X) [IsFiniteMeasure μ] {F : X → ℝ}
    (hF : Continuous F) (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / n.factorial * ∫ x, F x ^ n ∂μ)
      (∫ x, Real.exp (t * F x) ∂μ) := by
  have h := Complex.hasSum_re (hasSum_exp_integral μ (W := fun _ => 1) continuous_const
    (V := fun x => F x) (Complex.continuous_ofReal.comp hF) t)
  simpa only [mul_one, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    integral_complex_ofReal, Complex.ofReal_re] using h

theorem replica_sq {F : X → ℂ} (hF : Continuous F) :
    (∫ x, (F x).re ∂μ) ^ 2 ≤
      ∫ z, (F z.1 * conj (F z.2)).re ∂μ.prod μ := by
  have hr : Integrable (fun x => (F x).re) μ :=
    (Complex.continuous_re.comp hF).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hi : Integrable (fun x => (F x).im) μ :=
    (Complex.continuous_im.comp hF).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add]
  rw [integral_add (hr.mul_prod hr) (hi.mul_prod hi),
    integral_prod_mul (fun x => (F x).re) (fun x => (F x).re),
    integral_prod_mul (fun x => (F x).im) (fun x => (F x).im), sq]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

omit [Fintype I] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem continuous_word {Z : X → I → ℂ} (hZ : ∀ x, Continuous fun σ => Z σ x)
    (p : Fin n → I × Bool) : Continuous fun σ => word (Z σ) p := by
  refine continuous_finsetProd _ fun k _ => ?_
  by_cases h : (p k).2 = true
  · simpa only [signed, h, ↓reduceIte] using hZ (p k).1
  · simpa only [signed, h, Bool.false_eq_true, ↓reduceIte, Function.comp_def] using
      Complex.continuous_conj.comp (hZ (p k).1)

end Integral

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
