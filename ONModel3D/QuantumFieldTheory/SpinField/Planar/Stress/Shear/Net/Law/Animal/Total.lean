module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Animal.Packing

/-! One measurable sum over the separated witnesses of every possible
exploration. Its integral is controlled on the completed sample law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal

open Critical NonGaussian MeasureTheory Filter

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {r : Site → Ω → ℝ} {t : ℝ}

def total (r : Site → Ω → ℝ) (t : ℝ) (o : Site) (n : ℕ) (ω : Ω) :=
  ∑ T ∈ choices o n, tilt r t T ω

theorem total_measurable (hr : ∀ i, Measurable (r i)) (t : ℝ) (o : Site) (n : ℕ) :
    Measurable (total r t o n) :=
  Finset.measurable_fun_sum _ fun _ _ => tilt_measurable hr t _

omit [MeasurableSpace Ω] in
theorem total_nonneg (r : Site → Ω → ℝ) (t : ℝ) (o : Site) (n : ℕ) (ω : Ω) :
    0 ≤ total r t o n ω :=
  Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

omit [MeasurableSpace Ω] in
theorem total_bounded (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t)
    (o : Site) (n : ℕ) (ω : Ω) :
    total r t o n ω ≤ ∑ T ∈ choices o n, Real.exp (t*T.card) :=
  Finset.sum_le_sum fun T _ => tilt_le hb ht T ω

theorem total_integrable (hr : ∀ i, Measurable (r i))
    (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ t) (o : Site) (n : ℕ) :
    Integrable (total r t o n) ν :=
  integrable_finsetSum _ fun T _ => tilt_integrable hr hb ht T

theorem Small.total_integral (h : Small ν r (Real.exp (-t)))
    (hr : ∀ i, Measurable (r i)) (hb : ∀ i ω, r i ω ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 ≤ t) (o : Site) (n : ℕ) :
    (∫ ω, total r t o n ω ∂ν) ≤ Real.exp (entropy * (n+1)) := by
  unfold total
  rw [integral_finsetSum _ (fun T _ => tilt_integrable hr hb ht T)]
  have he (T) (hT : T ∈ choices o n) :
      (∫ ω, tilt r t T ω ∂ν) ≤ (2:ℝ)^(n+1) :=
    (h.tilt_integral hr hb ht (chosen hT).1).trans
      (pow_le_pow_right₀ one_le_two (chosen hT).2)
  refine (Finset.sum_le_sum he).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact entropy_bound _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Animal
end
