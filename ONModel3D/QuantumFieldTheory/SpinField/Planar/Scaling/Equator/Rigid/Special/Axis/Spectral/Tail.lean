module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

/-! # Polynomial tails for the reference spectrum -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {k : ℕ}

@[expose] noncomputable def tail (k : ℕ) (x : ℝ) := 1/(1+x)^k

theorem measurable_tail (k : ℕ) : Measurable (tail k) := by unfold tail; fun_prop

theorem tail_integrable (hq : 0 < q) (hk : q < k) : Integrable (tail k) (weight q) := by
  rw [weight,integrable_withDensity_iff_integrable_smul' (measurable_power q)
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have ha := (measurable_power q).ennreal_toReal.smul (measurable_tail k)
  have h₁ := (intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ) < 1 from zero_lt_one)).mpr
    (by linarith only [hq] : -1 < q-1)
  have h₂ := integrableOn_Ioi_rpow_of_lt
    (by linarith only [hk] : q-1-k < -1) (show (0:ℝ) < 1 from zero_lt_one)
  change IntegrableOn _ (Ioi (0:ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),integrableOn_union,
    integrableOn_Ioc_iff_integrableOn_Ioo]
  constructor
  · refine h₁.mono' ha.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx' := (mem_Ioo.mp hx).1

    rw [smul_eq_mul,Real.norm_eq_abs,ENNReal.toReal_ofReal (Real.rpow_nonneg hx'.le _),tail,
      abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (le_add_of_nonneg_right hx'.le))
        |>.trans one_div_one.le)
  refine h₂.mono' ha.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := zero_lt_one.trans (mem_Ioi.mp hx)

  rw [smul_eq_mul,Real.norm_eq_abs,ENNReal.toReal_ofReal (Real.rpow_nonneg hx'.le _),tail,
    abs_of_nonneg (by positivity),Real.rpow_sub hx' (q-1) k,Real.rpow_natCast,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ hx'.le (le_add_of_nonneg_left zero_le_one) k)

theorem tail_mem (hq : 0 < q) (hk : q < 2*(k:ℝ)) : MemLp (tail k) 2 (weight q) := by
  rw [memLp_two_iff_integrable_sq (measurable_tail k).aestronglyMeasurable]
  simp only [tail,div_pow,one_pow,← pow_mul]
  exact tail_integrable hq (show q < ((k*2:ℕ):ℝ) by push_cast; linarith only [hk])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
