module

public import ONModel3D.StatisticalMechanics.LeeYang.Mark

/-! Coordinate insertions and the linear source under the product of
the single-site laws, continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory

variable {I : Type*} {N : ℕ+}

theorem continuous_marks (a : Fin N) (l : List (I × Fin N)) : Continuous (marks a l) := by
  induction l with
  | nil => exact continuous_const
  | cons p l ih =>
    have hc : Continuous (spinChar a p) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        ((EuclideanSpace.proj p.2).continuous.comp
          (continuous_subtypeVal.comp (continuous_apply p.1))))
    exact hc.mul ih

variable [Fintype I]

theorem continuous_signal (a : Fin N) (x : Axis I N → ℝ) : Continuous (signal a x) :=
  continuous_finsetSum _ fun i _ => (source a i x).continuous_of_finiteDimensional.comp
    (continuous_subtypeVal.comp (continuous_apply i))

theorem signal_eq_sum (a : Fin N) (x : Axis I N → ℝ) (σ : I → Spin N) :
    signal a x σ = ∑ p : I × Fin N, (x (some p) : ℂ) * spinChar a p σ := by
  rw [signal, Fintype.sum_prod_type]
  simp only [source_apply, spinChar, mul_assoc, mul_left_comm (phase a _)]

theorem signal_smul (a : Fin N) (r : ℝ) (x : Axis I N → ℝ) (σ : I → Spin N) :
    signal a (r • x) σ = (r : ℂ) * signal a x σ := by
  simp only [signal_eq_sum, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum,
    mul_assoc]

theorem signal_add (a : Fin N) (x y : Axis I N → ℝ) (σ : I → Spin N) :
    signal a (x+y) σ = signal a x σ + signal a y σ := by
  simp only [signal_eq_sum, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]

theorem signal_beam (a : Fin N) (f : I → ℝ) (j : Fin N) (σ : I → Spin N) :
    signal a (beam f j) σ = phase a j * ∑ i, (f i : ℂ) * ((σ i).val j : ℂ) := by
  simp only [signal, source_beam, Finset.mul_sum, mul_assoc]

variable [DecidableEq I]

theorem marks_eq_prod (a : Fin N) (l : List (I × Fin N)) (σ : I → Spin N) :
    marks a l σ = ∏ i, factors a i l (σ i) := by
  induction l with
  | nil => simp [marks, factors]
  | cons p l ih =>
    have he (i : I) : factors a i (p :: l) (σ i) =
        (if p.1 = i then spinChar a p σ else 1) * factors a i l (σ i) := by
      by_cases hi : p.1 = i
      · subst i
        simp [factors, spinChar]
      · simp [factors, hi]
    simp only [marks, ih, he, Finset.prod_mul_distrib, Fintype.prod_ite_eq]

theorem mark_integral_prod (a : Fin N) (x : Axis I N → ℝ) (l : List (I × Fin N)) :
    (∫ σ, marks a l σ * Complex.exp (signal a x σ) ∂prior I N) =
      ∏ i, ∫ z : Spin N, factors a i l z * Complex.exp (source a i x z.val) ∂sphereLaw N := by
  simp only [marks_eq_prod, signal, Complex.exp_sum, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_eq_prod (E := fun _ : I => Spin N)
    (fun i z => factors a i l z * Complex.exp (source a i x z.val)) (μ := fun _ => sphereLaw N)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
