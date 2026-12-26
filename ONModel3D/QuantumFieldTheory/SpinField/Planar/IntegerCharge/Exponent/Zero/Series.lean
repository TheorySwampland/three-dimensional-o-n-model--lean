module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Bound

/-! The zero column of the two-source pencil gives the normalized
coefficients of the source series. On the negative real axis these
coefficients give an alternating series for the reciprocal parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero

open Scaling Scaling.FirstZero

variable {μ : FieldLaw 2} {A : Source}

private theorem column (μ : FieldLaw 2) (A : Source) (k : ℕ) :
    Pencil.coeff μ A (A 0) k 0 = coefficient μ A k := by
  simp [Pencil.coeff, Pencil.word, coefficient, sq]

theorem coeff_cast (hm : RegularLaw μ) (ha : Valid A) (k : ℕ) :
    coefficient μ A k = (‖coefficient μ A k‖ : ℂ) := by
  simpa only [column] using Pencil.coeff_eq_norm hm ha (ha 0) k 0

theorem coeff_step (hm : RegularLaw μ) (ha : Valid A) (k : ℕ) :
    ((k : ℝ) + 1) * ‖coefficient μ A (k+1)‖ ≤
      ‖coefficient μ A 1‖ * ‖coefficient μ A k‖ := by
  have he : ‖coefficient μ A 1‖ = Pencil.price μ (A 0) (A 1) := by
    simp [coefficient, Pencil.price]
  rw [he]
  simpa only [column] using Pencil.coeff_left hm ha (ha 0) k 0

theorem real_series (hm : RegularLaw μ) (ha : Valid A) (u : ℝ) (hu : 0 < u) :
    ∃ s : ℝ, HasSum (fun k => (-1 : ℝ)^k * (‖coefficient μ A k‖ / u^k)) s ∧
      sourceValue μ A u = (s : ℂ) := by
  let f (k : ℕ) := (-1 : ℝ)^k * (‖coefficient μ A k‖ / u^k)
  have hs : HasSum (fun k => (f k : ℂ)) (sourceValue μ A u) := by
    rw [sourceValue_eq, ← series_sq hm ha, div_pow, Complex.I_sq,
      ← Complex.ofReal_pow, Real.sq_sqrt hu.le]
    refine (series_hasSum hm ha _).congr_fun fun k => ?_
    simp only [f, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_div, ← coeff_cast hm ha, div_pow]
    ring
  have ht : Summable f := Complex.summable_ofReal.mp hs.summable
  exact ⟨_, ht.hasSum, hs.unique (Complex.hasSum_ofReal.mpr ht.hasSum)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Zero
