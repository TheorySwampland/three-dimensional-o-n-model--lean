module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Exterior

/-!
# A positive-field partition comparison for the punctured volume

Expand powers of a nonnegative real profile in first-coordinate
spin moments. Completing the missing bonds bounds the absolute value
of every coefficient by the corresponding full-lattice moment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical Construction Construction.ContactGrid NonGaussian MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R : ℕ} {w : Site → ℝ}

theorem potential_integral_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ)
    (w : Site → ℝ) : 0 < ∫ σ, potential R w σ ∂ν.toMeasure :=
  integral_exp_pos ((potential_bounded _ _).integrable _)

theorem abs_signal_moment (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (hw : ∀ x, 0 ≤ w x) (m : ℕ) :
    |∫ σ, signal R w σ ^ m ∂(Report.freeLaw (volume R)).toMeasure| ≤
      ∫ σ, signal R w σ ^ m ∂ν.toMeasure := by
  change |∫ σ, Report.scalar (middle R) w 0 σ ^ m ∂(Report.freeLaw (volume R)).toMeasure| ≤
    ∫ σ, Report.scalar (middle R) w 0 σ ^ m ∂ν.toMeasure
  rw [Report.scalar_moment, Report.scalar_moment]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  have hp : 0 ≤ ∏ i, w (y i).val := Finset.prod_nonneg fun _ _ => hw _
  rw [abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (spinMoment_volume_le hν
    (fun i => left_subset R (middle_subset R (y i).property)) _) hp

theorem pressure_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (hw : ∀ x, 0 ≤ w x) :
    (∫ σ, potential R w σ ∂(Report.freeLaw (volume R)).toMeasure) ≤
      ∫ σ, potential R w σ ∂ν.toMeasure :=
  Report.pressure_of_moments (continuous_signal R w) (continuous_signal R w)
    (fun m => (le_abs_self _).trans (abs_signal_moment hν R hw m))

theorem pressure_ge_one (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (hw : ∀ x, 0 ≤ w x) :
    1 ≤ ∫ σ, potential R w σ ∂ν.toMeasure := by
  have hh := Report.pressure_of_moments (q := ν) (ν := ν)
    (continuous_const (y := (0:ℝ))) (continuous_signal R w)
  have he (m : ℕ) : (∫ _ : SpinConfiguration 2, (0:ℝ)^m ∂ν.toMeasure) ≤
      ∫ σ, signal R w σ ^ m ∂ν.toMeasure := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · rw [zero_pow hm.ne', integral_zero]
      exact (abs_nonneg _).trans (abs_signal_moment hν R hw m)
  simpa only [Real.exp_zero, integral_const, probReal_univ, one_smul, potential] using hh he

theorem exp_signal_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (hw : ∀ x, 0 ≤ w x) (a : ℝ) :
    (∫ σ, Real.exp (a * signal R w σ) ∂(Report.freeLaw (volume R)).toMeasure) ≤
      ∫ σ, Real.exp (|a| * signal R w σ) ∂ν.toMeasure := by
  apply Report.pressure_of_moments ((continuous_signal R w).const_mul a)
    ((continuous_signal R w).const_mul |a|)
  intro m
  simp only [mul_pow, integral_const_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_signal_moment hν R hw m) (by positivity)

theorem exp_abs_signal_le (hν : IsFreeBoundaryState betaChi ν) (R : ℕ)
    (hw : ∀ x, 0 ≤ w x) :
    (∫ σ, Real.exp (2 * |signal R w σ|) ∂(Report.freeLaw (volume R)).toMeasure) ≤
      2 * ∫ σ, Real.exp (2 * signal R w σ) ∂ν.toMeasure := by
  let q := Report.freeLaw (volume R)
  have hi (a : ℝ) : Integrable (fun σ => Real.exp (a * signal R w σ)) q.toMeasure :=
    (IsBoundedObservable.of_continuous ((continuous_signal R w).const_mul a).rexp).integrable _
  have hm : Integrable (fun σ => Real.exp (2 * |signal R w σ|)) q.toMeasure :=
    (IsBoundedObservable.of_continuous ((continuous_signal R w).abs.const_mul _).rexp).integrable _
  have hu := exp_signal_le hν R hw 2
  have hv := exp_signal_le hν R hw (-2)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hv
  rw [two_mul]
  refine (integral_mono hm ((hi 2).add (hi (-2))) (fun σ => ?_)).trans ?_
  · simp only [Pi.add_apply]
    rcases le_total 0 (signal R w σ) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h, mul_neg, neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  · simp only [Pi.add_apply]
    rw [integral_add (hi 2) (hi (-2))]
    exact add_le_add hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
