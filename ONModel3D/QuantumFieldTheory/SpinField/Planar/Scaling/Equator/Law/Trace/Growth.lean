module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Majorant

/-! A bound on the normalized Laplace reading controls a monotone
energy density. The proof uses only the interval from x to 2x. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace

open Filter MeasureTheory Set
open scoped NNReal ENNReal

def energy (d : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal ((Ioi 0).indicator d x)

variable {d v : ℝ → ℝ} {B : ℝ}

theorem laplace_lower (hm : Monotone d) {x : ℝ} (hx : 0 < x)
    (hi : Integrable (fun y => Real.exp (-(x⁻¹ * y))) (energy d)) :
    d x * Real.exp (-2) * x ≤ ∫ y, Real.exp (-(x⁻¹ * y)) ∂energy d := by
  let f (y : ℝ) := ENNReal.ofReal ((Ioi 0).indicator d y)
  let g (y : ℝ) := (f y).toReal * Real.exp (-(x⁻¹ * y))
  have hf : Measurable f := (hm.measurable.indicator measurableSet_Ioi).ennreal_ofReal
  have ht : ∀ᵐ y, f y < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  have hg : Integrable g volume := (integrable_withDensity_iff_integrable_smul' hf ht).mp hi
  have hl (y : ℝ) (hy : y ∈ Ioc x (2 * x)) : d x * Real.exp (-2) ≤ g y := by
    have hy' : y ∈ Ioi (0 : ℝ) := hx.trans hy.1
    have hxy : x⁻¹ * y ≤ 2 := (inv_mul_le_iff₀ hx).mpr (by simpa [mul_comm] using hy.2)
    unfold g f
    rw [indicator_of_mem hy', ENNReal.toReal_ofReal']
    exact mul_le_mul ((hm hy.1.le).trans (le_max_left _ _))
      (Real.exp_le_exp.mpr (neg_le_neg hxy)) (Real.exp_pos _).le (le_max_right _ _)
  have h := setIntegral_ge_of_const_le_real measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) hl hg.integrableOn
  rw [Real.volume_real_Ioc_of_le (by linarith), show 2 * x - x = x by ring] at h
  unfold energy
  rw [integral_withDensity_eq_integral_toReal_smul hf ht]
  exact h.trans (setIntegral_le_integral hg (.of_forall fun y =>
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le))

theorem quintic_of_laplace (hm : Monotone d) (hb : ∀ t, v t ≤ B)
    (hi : ∀ r : ℝ, 0 < r → Integrable (fun x => Real.exp (-(r * x))) (energy d))
    (hv : ∀ r : ℝ, 0 < r →
      (∫ x, Real.exp (-(r * x)) ∂energy d) = (r ^ 6)⁻¹ * v (Real.log r)) :
    energy d ≤ quintic ⟨Real.exp 2 * |B|, by positivity⟩ := by
  let C : ℝ≥0 := ⟨Real.exp 2 * |B|, by positivity⟩
  change energy d ≤ quintic C
  unfold quintic energy
  rw [← Measure.coe_nnreal_smul, ← withDensity_smul _ (by fun_prop)]
  apply withDensity_mono
  refine .of_forall fun x => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : 0 < x
  · rw [indicator_of_mem (mem_Ioi.mpr hx), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hl := laplace_lower hm hx (hi x⁻¹ (by positivity))
    rw [hv _ (by positivity), inv_pow, inv_inv] at hl
    have hu := hl.trans (mul_le_mul_of_nonneg_left ((hb _).trans (le_abs_self _)) (by positivity))
    calc
      d x = d x * Real.exp (-2) * x * (Real.exp 2 / x) := by
        rw [Real.exp_neg]
        field_simp
      _ ≤ x ^ 6 * |B| * (Real.exp 2 / x) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = ↑C * x ^ 5 := by
        change _ = Real.exp 2 * |B| * x ^ 5
        field_simp
  · rw [indicator_of_notMem (show x ∉ Ioi 0 from hx), ENNReal.ofReal_zero]
    exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace
end
