module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Separated

/-! The real charge average is the real part of the complex average.
The two subboxes have their own, strictly positive, cardinalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {β : ℝ} [IsBoundaryPhase β]
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {R M : ℕ} {D E : Finset Site}

theorem card_box_pos (R : ℕ) : 0 < (box R).card := by
  rw [Pressure.box_card]
  positivity

theorem Separated.left_pos (h : Separated ν M R D E) : 0 < D.card :=
  Nat.pos_of_ne_zero fun he => by
    have h' := h.card_left
    rw [he, mul_zero] at h'
    exact (card_box_pos R).not_ge h'

theorem Separated.right_pos (h : Separated ν M R D E) : 0 < E.card :=
  Nat.pos_of_ne_zero fun he => by
    have h' := h.card_right
    rw [he, mul_zero] at h'
    exact (card_box_pos R).not_ge h'

theorem scale_pos (hν : IsFreeBoundaryState β ν) (R : ℕ) : 0 < scale ν R :=
  Real.sqrt_pos.mpr (div_pos (mass_pos hν R) (Nat.cast_pos.mpr (card_box_pos R)))

theorem scale_sq (hν : IsFreeBoundaryState β ν) (R : ℕ) :
    scale ν R ^ 2 = mass ν R / (box R).card :=
  Real.sq_sqrt (div_nonneg (mass_pos hν R).le (Nat.cast_nonneg _))

theorem continuous_q (x : Site) : Continuous (fun σ : SpinConfiguration 2 => q σ x) :=
  XY.continuous_re.comp ((XY.point.continuous.comp (continuous_apply x)).pow 2)

theorem continuous_average (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (D : Finset Site) : Continuous (average ν R D) :=
  (continuous_finsetSum D fun x _ => continuous_q x).div_const _

theorem continuous_complexAverage (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (D : Finset Site) : Continuous (complexAverage ν R D) :=
  (continuous_finsetSum D fun x _ =>
    (continuous_subtypeVal.comp (XY.point.continuous.comp (continuous_apply x))).pow 2).div_const _

theorem complexAverage_re (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (D : Finset Site) (σ : SpinConfiguration 2) :
    (complexAverage ν R D σ).re = average ν R D σ := by
  rw [complexAverage, average, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv, Complex.re_sum]
  simp only [q, XY.re, Circle.coe_pow]

theorem average_sq_le (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (D : Finset Site) (σ : SpinConfiguration 2) :
    average ν R D σ ^ 2 ≤ ‖complexAverage ν R D σ‖ ^ 2 := by
  rw [← complexAverage_re, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge
end
