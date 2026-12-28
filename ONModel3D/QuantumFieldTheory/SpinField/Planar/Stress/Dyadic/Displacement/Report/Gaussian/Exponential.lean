module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Time

/-!
# Control of the exponential difference by overlap energy
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

theorem exp_le (x y : ℝ) : Real.exp x - Real.exp y ≤ (x-y) * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at h
  linarith only [h]

theorem exp_abs_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ |x-y| * Real.exp x + |x-y| * Real.exp y := by
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · exact (exp_le x y).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_pos _).le).trans (le_add_of_nonneg_right (by positivity)))
  · rw [abs_sub_comm x y]
    exact (exp_le y x).trans ((mul_le_mul_of_nonneg_right (le_abs_self _)
      (Real.exp_pos _).le).trans (le_add_of_nonneg_left (by positivity)))

theorem exp_diff (ht : 0 ≤ t) (x y : ℝ) :
    2*t*|Real.exp x - Real.exp y| ≤
      2*(x-y)^2 + t^2 * ((Real.exp x)^2 + (Real.exp y)^2) := by
  have hu := two_mul_le_add_sq |x-y| (t * Real.exp x)
  have hv := two_mul_le_add_sq |x-y| (t * Real.exp y)
  rw [sq_abs] at hu hv
  linarith only [hu,hv,mul_le_mul_of_nonneg_left (exp_abs_le x y)
    (by positivity : 0 ≤ 2*t)]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X Y : Ω → ℝ} {C : ℝ}

theorem integral_exp_diff (ht : 0 < t)
    (hi : Integrable (fun ω => (X ω - Y ω)^2) μ)
    (hx : Integrable (fun ω => (Real.exp (X ω))^2) μ)
    (hy : Integrable (fun ω => (Real.exp (Y ω))^2) μ)
    (hd : (∫ ω, (X ω - Y ω)^2 ∂μ) ≤ t^2)
    (hC : (∫ ω, (Real.exp (X ω))^2 ∂μ) ≤ C)
    (hC' : (∫ ω, (Real.exp (Y ω))^2 ∂μ) ≤ C) :
    (∫ ω, |Real.exp (X ω)-Real.exp (Y ω)| ∂μ) ≤ (C+1)*t := by
  have hh := integral_mono_of_nonneg
    (f := fun ω => 2*t*|Real.exp (X ω)-Real.exp (Y ω)|)
    (.of_forall fun _ => by positivity)
    ((hi.const_mul 2).fun_add ((hx.fun_add hy).const_mul (t^2)))
    (.of_forall fun ω => exp_diff ht.le (X ω) (Y ω))
  rw [integral_const_mul,integral_add (hi.const_mul 2) ((hx.fun_add hy).const_mul (t^2)),
    integral_const_mul,integral_const_mul,integral_add hx hy] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*t)
  exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add hC hC') (sq_nonneg _))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
