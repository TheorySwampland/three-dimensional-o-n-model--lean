module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Axial.Row

/-! Applying a continuous multiplier to the transverse Fourier series.
The absolute two-dimensional bound gives an absolutely summable axial
coefficient sequence, including at nonpositive time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

open Diagonal (Table norm_wave)
open Harmonic (angles)

variable {c : Table} {f : ℝ → ℝ}

theorem angle_next (j : ℤ) (x : ℝ) :
    (Real.cos (4*x) : ℂ) * Harmonic.wave j x =
      (Harmonic.wave (j+1) x + Harmonic.wave (j-1) x) / 2 := by
  have h : (Harmonic.wave 1 x).re = Real.cos (4*x) := by
    rw [Harmonic.wave, Complex.exp_re]
    simp
  rw [Harmonic.wave_add, sub_eq_add_neg, Harmonic.wave_add, Harmonic.wave_neg,
    ← mul_add, Complex.add_conj, h]
  push_cast
  ring

def anglesData (hc : Summable (Function.uncurry c)) (n : ℤ) : Data ℝ where
  μ := angles
  integrable _ := Harmonic.integrable_angles
  density := row c n
  continuous := row_continuous hc n
  phase := Harmonic.wave
  regular := Harmonic.wave_continuous
  unit := Harmonic.wave_norm
  y x := Real.cos (4*x)
  coordinate := by fun_prop
  range _ := Set.mem_Icc.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  next := angle_next

def coefficient (c : Table) (f : ℝ → ℝ) (n : ℤ) : ℂ :=
  ∫ x, (f (Real.cos (4*x)) : ℂ) * row c n x ∂angles

theorem coefficient_eq (hc : Summable (Function.uncurry c)) (f : ℝ → ℝ) (n : ℤ) :
    coefficient c f n = (anglesData hc n).test f 0 := by
  simp only [coefficient, Data.test, Data.term, anglesData, Harmonic.wave_zero, mul_one]

theorem cutoff_bound (hf : Continuous f) :
    ∃ C : ℝ, ∀ x : ℝ, ‖(f (Real.cos (4*x)) : ℂ)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨C, fun x => ?_⟩
  rw [Complex.norm_real]
  exact hC _ (Set.mem_Icc.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)

theorem coefficient_sum (hc : Summable (Function.uncurry c)) (hf : Continuous f) :
    Summable (coefficient c f) := by
  obtain ⟨C,hC⟩ := cutoff_bound hf
  refine Summable.of_norm_bounded ((cost_sum hc).mul_left C) fun n => ?_
  have he (x) : ‖(f (Real.cos (4*x)) : ℂ) * row c n x‖ ≤ C * cost c n := by
    rw [norm_mul]
    exact mul_le_mul (hC x) (row_cost hc n x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  simpa only [coefficient, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := angles) (Eventually.of_forall he)

theorem fourier_integral (hc : Summable (Function.uncurry c)) (hf : Continuous f)
    (q : ℝ) :
    (∫ x, (f (Real.cos (4*x)) : ℂ) * Diagonal.fourier c q (4*x) ∂angles) =
      ∑' n, coefficient c f n * Diagonal.wave n q := by
  obtain ⟨C,hC⟩ := cutoff_bound hf
  let F := fun n x => (f (Real.cos (4*x)) : ℂ) * (row c n x * Diagonal.wave n q)
  have ht (x : ℝ) : (f (Real.cos (4*x)) : ℂ) * Diagonal.fourier c q (4*x) = ∑' n, F n x := by
    simp only [fourier_row hc, F, tsum_mul_left]
  have hF (n) : Continuous (F n) :=
    (Complex.continuous_ofReal.comp
      (hf.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).mul
        ((row_continuous hc n).mul continuous_const)
  have hb (n x) : ‖F n x‖ ≤ C * cost c n := by
    simp only [F, norm_mul, norm_wave, mul_one]
    exact mul_le_mul (hC x) (row_cost hc n x) (norm_nonneg _) ((norm_nonneg _).trans (hC x))
  simp_rw [ht]
  rw [integral_tsum ((cost_sum hc).mul_left C) hF hb]
  refine tsum_congr fun n => ?_
  simp only [F, coefficient, ← mul_assoc, integral_mul_const]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Axial
end
