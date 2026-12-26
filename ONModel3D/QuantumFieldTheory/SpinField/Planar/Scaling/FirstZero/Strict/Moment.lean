module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word
import Mathlib.Data.Nat.Choose.Sum

/-! Expand an even power of the real component into magnetic words.
Charge neutrality leaves exactly the middle binomial coefficient.
This calculation uses only the regularity of the given law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory
open List (replicate)
open scoped ComplexConjugate

variable {μ : FieldLaw 2} {f : RealTest}

private theorem unequal (hm : RegularLaw μ) (hf : Window f) {m n : ℕ} (h : m ≠ n) :
    moment μ (replicate m f) (replicate n f) = 0 := by
  let x : Label := ⟨f,hf⟩
  simpa only [table, List.map_replicate, x] using
    hm.stable.symmetric.neutral (replicate m x) (replicate n x) (by simpa using h)

private theorem even_integral (hm : RegularLaw μ) (hf : Window f) (k : ℕ) :
    ((∫ ω : Field 2, (2 * ω (componentTest 0 f))^(2*k) ∂μ.toMeasure : ℝ) : ℂ) =
      moment μ (replicate k f) (replicate k f) * ((2*k).choose k : ℂ) := by
  have hi (m n : ℕ) : Integrable (fun ω : Field 2 =>
      magnetic ω f ^ m * conj (magnetic ω f) ^ n) μ.toMeasure := by
    simpa only [List.map_replicate, List.prod_replicate, map_pow] using
      integrable_word hm.products (replicate m f) (replicate n f)
  have hw (m n : ℕ) :
      (∫ ω : Field 2, magnetic ω f ^ m * conj (magnetic ω f) ^ n ∂μ.toMeasure) =
        moment μ (replicate m f) (replicate n f) := by
    simp only [moment, List.map_replicate, List.prod_replicate, map_pow]
  have ha (ω : Field 2) : ((2 * ω (componentTest 0 f) : ℝ) : ℂ) =
      magnetic ω f + conj (magnetic ω f) := by
    rw [Complex.add_conj]
    simp [magnetic]
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_pow, ha, add_pow]
  rw [integral_finsetSum _ (fun m _ => (hi m (2*k-m)).mul_const _)]
  simp only [integral_mul_const, hw]
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega))]
  · rw [show 2*k-k = k by omega]
  intro m hm' hne
  rw [Finset.mem_range] at hm'
  rw [unequal hm hf (show m ≠ 2*k-m by omega), zero_mul]

theorem RegularLaw.even_moment (hm : RegularLaw μ) (hf : Window f) (k : ℕ) :
    (2 : ℝ)^(2*k) * (∫ ω : Field 2, ω (componentTest 0 f)^(2*k) ∂μ.toMeasure) =
      (moment μ (replicate k f) (replicate k f)).re * ((2*k).choose k : ℝ) := by
  have he := congrArg Complex.re (even_integral hm hf k)
  simpa only [mul_pow, integral_const_mul, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, mul_zero, sub_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
