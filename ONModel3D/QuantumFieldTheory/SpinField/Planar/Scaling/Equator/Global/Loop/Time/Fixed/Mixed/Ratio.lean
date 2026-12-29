module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Length measure on the sampled ratio interval is paid by the opening
law, at either the original or twice the sampled label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed

open Filter MeasureTheory Real Set

variable {p : ℝ}

open Potential.Power (law)
open UniqueCFT.Selection.FiniteArm

variable {f : ℝ → ℝ} {c : ℝ}

private theorem unit (hp : p ∈ Ioc (0:ℝ) (1/384)) (hm : Measurable f)
    (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ f z) (hi : Integrable f (law p)) :
    IntervalIntegrable f volume 0 1 ∧
      (∫ z in (0:ℝ)..1, f z) ≤ (∫ z, f z ∂law p)/p := by
  let g (z : ℝ) := p*z^(p-1)*f z
  have hg : IntegrableOn g (Ioc (0:ℝ) 1) := by
    have hm' : Measurable (fun z : ℝ => ENNReal.ofReal (p * z^(p-1))) :=
      ((measurable_id.pow_const _).const_mul p).ennreal_ofReal
    rw [law,integrable_withDensity_iff_integrable_smul' hm' (.of_forall fun _ =>
      ENNReal.ofReal_lt_top)] at hi
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [ENNReal.toReal_ofReal (mul_nonneg hp.1.le (rpow_nonneg hz.1.le _)),smul_eq_mul]
  have hle (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) : p*f z ≤ g z := by
    have hh := rpow_le_rpow_of_exponent_ge hz.1 hz.2
      (show p-1 ≤ 0 by linarith only [hp.2])
    rw [rpow_zero] at hh
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hp.1.le hh) (hn z hz)
  have hj : IntegrableOn (fun z => p*f z) (Ioc (0:ℝ) 1) := by
    refine hg.mono' (hm.const_mul p).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg hp.1.le (hn z hz))]
    exact hle z hz
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr ?_,?_⟩
  · simpa only [IntegrableOn,mul_div_cancel_left₀ _ hp.1.ne'] using hj.div_const p
  rw [intervalIntegral.integral_of_le zero_le_one,le_div_iff₀ hp.1,mul_comm,← integral_const_mul,
    Potential.Power.integral hp.1,slopeMoment]
  exact setIntegral_mono_on hj hg measurableSet_Ioc hle

theorem ratio (hp : p ∈ Ioc (0:ℝ) (1/384)) (hm : Measurable f)
    (hn : ∀ z ∈ Ioc (0:ℝ) 1, 0 ≤ f z) (hi : Integrable f (law p))
    (hc : c ∈ Icc (1:ℝ) 2) :
    IntegrableOn (fun z => f (c*z)) (Icc (1/32) (1/16)) ∧
    (∫ z in Icc (1/32:ℝ) (1/16), f (c*z)) ≤ (∫ z, f z ∂law p)/p := by
  obtain ⟨hj,hb⟩ := unit hp hm hn hi
  have ht : 0 < c := zero_lt_one.trans_le hc.1
  have he : (1/16:ℝ) ≤ 1/c := (le_div_iff₀ ht).mpr (by linarith only [hc.2])
  have hk := hj.comp_mul_left (c := c)
  rw [zero_div] at hk
  have hset : Icc (1/32:ℝ) (1/16) ⊆ Ioc 0 (1/c) :=
    Icc_subset_Ioc (by norm_num) he
  have hh := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (div_pos one_pos ht).le).mp hk).mono_set hset
  refine ⟨hh,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num :
    (1/32:ℝ) ≤ 1/16), intervalIntegral.integral_comp_mul_left f ht.ne',smul_eq_mul]
  have hu : c*(1/16:ℝ) ≤ 1 := by linarith only [hc.2]
  have hl : 0 ≤ c*(1/32:ℝ) := mul_nonneg ht.le (by norm_num)
  have hm' : c*(1/32:ℝ) ≤ c*(1/16:ℝ) := by linarith only [ht]
  have hx := intervalIntegral.integral_mono_interval hl hm' hu
    ((ae_restrict_mem measurableSet_Ioc).mono hn) hj
  have hpos : 0 ≤ ∫ z in (0:ℝ)..1, f z :=
    by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_nonneg measurableSet_Ioc hn
  exact (mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht.le)).trans
    ((mul_le_of_le_one_left hpos (inv_le_one_of_one_le₀ hc.1)).trans hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Mixed
end
