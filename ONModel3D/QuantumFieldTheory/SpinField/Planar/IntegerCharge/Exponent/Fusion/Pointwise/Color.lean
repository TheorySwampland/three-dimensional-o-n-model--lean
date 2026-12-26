module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup

/-! A sign only changes the coefficient of the second spin component.
Expand in all component assignments before taking expectations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Scaling Scaling.Collision Scaling.FirstZero MeasureTheory

variable {μ : FieldLaw 2} {n : ℕ}

private theorem probe_eq (p : Fin n → Sign) (f : Fin n → RealTest) :
    probe p f = fun ω : Field 2 => ∑ l : Fin n → Fin 2,
      color p l * ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ) := by
  funext ω
  let Z (i : Fin n) (a : Fin 2) :=
    factor (p i) a * (ω (componentTest a (f i)) : ℂ)
  refine Eq.trans (b := ∏ i, ∑ a, Z i a) ?_ ?_
  · unfold probe
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Fin.sum_univ_two, Z, factor, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    cases p i <;> simp only [Sign.eval, magnetic, map_add, map_mul, Complex.conj_ofReal] <;> rfl
  · rw [Fintype.prod_sum]
    simp only [Z, Finset.prod_mul_distrib, Complex.ofReal_prod, color]

private theorem term_integrable (hp : HasProducts μ) (p : Fin n → Sign)
    (f : Fin n → RealTest) (l : Fin n → Fin 2) :
    Integrable (fun ω : Field 2 =>
      color p l * ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ)) μ.toMeasure :=
  (hp n fun i => componentTest (l i) (f i)).ofReal.const_mul _

theorem probe_integrable (hp : HasProducts μ) (p : Fin n → Sign) (f : Fin n → RealTest) :
    Integrable (probe p f) μ.toMeasure := by
  rw [probe_eq]
  exact integrable_finsetSum _ fun l _ => term_integrable hp p f l

theorem expansion (hp : HasProducts μ) (p : Fin n → Sign) (f : Fin n → RealTest) :
    (∫ ω, probe p f ω ∂μ.toMeasure) =
      ∑ l : Fin n → Fin 2, color p l * (Ball.RealWord μ l f : ℂ) := by
  rw [probe_eq, integral_finsetSum _ (fun l _ => term_integrable hp p f l)]
  simp only [integral_const_mul, integral_complex_ofReal, Ball.RealWord, mixedMoment]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
