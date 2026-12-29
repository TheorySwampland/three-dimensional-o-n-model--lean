module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Moment
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Information from total variation and one higher moment

Small values of the density are controlled by its distance to the constant
one, and large values by the moment of order three halves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Decouple

open MeasureTheory InformationTheory
open Recovery.Block.Compact (Joint Moment)

theorem divergence {k r : ℝ} (hk : 0 ≤ k) (hr : 1 ≤ r) :
    klFun k ≤ r^4 * |k-1| + 4/r * k^(3/2:ℝ) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hr₁ : 1 ≤ r^4 := one_le_pow₀ hr
  have hp : 0 ≤ k^(3/2:ℝ) := Real.rpow_nonneg hk _
  rcases le_or_gt k (r^4) with h | h
  · have hl : klFun k ≤ (k-1)^2 := by
      rcases hk.eq_or_lt with rfl | hk'
      · simp [klFun_apply]
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hk') hk
      rw [klFun_apply]
      linarith only [hh]
    have ha : |k-1| ≤ r^4 := abs_le.mpr ⟨by linarith only [hk,hr₁],by linarith only [h]⟩
    have hs : (k-1)^2 ≤ r^4 * |k-1| := by
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    have hn : 0 ≤ 4/r * k^(3/2:ℝ) := by positivity
    linarith only [hl,hs,hn]
  have hk' : 0 < k := (pow_pos hr₀ 4).trans h
  have hl := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hk (show (0:ℝ) < 1/4 by norm_num)) hk
  have hq : r ≤ k^(1/4:ℝ) := by
    have h' := Real.rpow_le_rpow (pow_nonneg hr₀.le 4) h.le (show (0:ℝ) ≤ 1/4 by norm_num)
    rwa [← Real.rpow_natCast r 4,← Real.rpow_mul hr₀.le,
      show ((4:ℕ):ℝ) * (1/4) = 1 by norm_num,Real.rpow_one] at h'
  have he : k^(3/2:ℝ) = k * k^(1/4:ℝ) * k^(1/4:ℝ) := by
    nth_rewrite 2 [← Real.rpow_one k]
    rw [← Real.rpow_add hk',← Real.rpow_add hk']
    norm_num
  have hm : r * (k * k^(1/4:ℝ)) ≤ k^(3/2:ℝ) := by
    rw [he,mul_comm r]
    exact mul_le_mul_of_nonneg_left hq (mul_nonneg hk (Real.rpow_nonneg hk _))
  have hd : k * (k^(1/4:ℝ) / (1/4)) ≤ 4/r * k^(3/2:ℝ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hr₀]
    linarith only [hm]
  have hn : 0 ≤ r^4 * |k-1| := by positivity
  rw [klFun_apply]
  linarith only [hl,hd,hn,h,hr₁]

variable {Ω X Y : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
  [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ} {a : Ω → X} {b : Ω → Y} {C r : ℝ}

/-- The two readings are the image of the density on two independent samples. -/
theorem image (h : Joint μ mA mB K) (hA : mA ≤ m) (hB : mB ≤ m)
    (ha : Measurable[mA] a) (hb : Measurable[mB] b) :
    μ.map (fun σ => (a σ,b σ)) =
      ((μ.prod μ).withDensity fun q => ENNReal.ofReal (K q)).map (Prod.map a b) := by
  have ha' : Measurable a := ha.mono hA le_rfl
  have hb' : Measurable b := hb.mono hB le_rfl
  have hab : Measurable[mA.prod mB] (Prod.map a b) :=
    (ha.comp (@measurable_fst Ω Ω mA mB)).prodMk (hb.comp (@measurable_snd Ω Ω mA mB))
  have hab' : Measurable (Prod.map a b) := ha'.prodMap hb'
  ext S hS
  have ht := h.test ((Prod.map a b ⁻¹' S).indicator fun _ => 1)
    ((@measurable_const _ _ _ (mA.prod mB) (1:ℝ)).indicator (hab hS)) fun q => by
      by_cases hq : q ∈ Prod.map a b ⁻¹' S <;> simp [hq]
  have h₁ : (∫ σ, (Prod.map a b ⁻¹' S).indicator (fun _ => (1:ℝ)) (σ,σ) ∂μ) =
      μ.real ((fun σ => (a σ,b σ)) ⁻¹' S) := by
    rw [← integral_indicator_one ((ha'.prodMk hb') hS)]
    rfl
  have h₂ : (∫ q, K q * (Prod.map a b ⁻¹' S).indicator (fun _ => (1:ℝ)) q ∂μ.prod μ) =
      ∫ q in Prod.map a b ⁻¹' S, K q ∂μ.prod μ := by
    rw [← integral_indicator (hab' hS)]
    refine integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q ∈ Prod.map a b ⁻¹' S <;> simp [hq]
  rw [h₁,h₂] at ht
  rw [Measure.map_apply (ha'.prodMk hb') hS,Measure.map_apply hab' hS,
    withDensity_apply _ (hab' hS),← ofReal_integral_eq_lintegral_ofReal h.integrable.integrableOn
      (.of_forall h.nonneg),← ht,ofReal_measureReal]

theorem information_bound (h : Joint μ mA mB K) (hA : mA ≤ m) (hB : mB ≤ m)
    (ha : Measurable[mA] a) (hb : Measurable[mB] b) (hm : Moment μ K C) (hr : 1 ≤ r) :
    (klDiv (μ.map fun σ => (a σ,b σ)) ((μ.map a).prod (μ.map b))).toReal ≤
      r^4 * (∫ q, |K q - 1| ∂μ.prod μ) + 4/r * C := by
  have ha' : Measurable a := ha.mono hA le_rfl
  have hb' : Measurable b := hb.mono hB le_rfl
  have hK : Measurable K := h.measurable.mono (sup_le_sup (MeasurableSpace.comap_mono hA)
    (MeasurableSpace.comap_mono hB)) le_rfl
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hi : Integrable (fun q => r^4 * |K q - 1| + 4/r * K q ^ (3/2:ℝ)) (μ.prod μ) :=
    ((h.integrable.sub (integrable_const 1)).abs.const_mul _).add (hm.1.const_mul _)
  have hkl : Integrable (fun q => klFun (K q)) (μ.prod μ) := by
    refine hi.mono' (measurable_klFun.comp hK).aestronglyMeasurable (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (klFun_nonneg (h.nonneg q))]
    exact divergence (h.nonneg q) hr
  have hfin : IsFiniteMeasure ((μ.prod μ).withDensity fun q => ENNReal.ofReal (K q)) :=
    isFiniteMeasure_withDensity_ofReal h.integrable.2
  have hle : klDiv (μ.map fun σ => (a σ,b σ)) ((μ.map a).prod (μ.map b)) ≤
      ENNReal.ofReal (∫ q, klFun (K q) ∂μ.prod μ) := by
    rw [image h hA hB ha hb,Measure.map_prod_map _ _ ha' hb']
    refine (klDiv_map_le _ _ (ha'.prodMap hb')).trans_eq ?_
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _),
      ofReal_integral_eq_lintegral_ofReal hkl (.of_forall fun q => klFun_nonneg (h.nonneg q))]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_withDensity (μ.prod μ) hK.ennreal_ofReal] with q hq
    rw [hq,ENNReal.toReal_ofReal (h.nonneg q)]
  refine (ENNReal.toReal_le_of_le_ofReal
    (integral_nonneg fun q => klFun_nonneg (h.nonneg q)) hle).trans ?_
  refine (integral_mono hkl hi fun q => divergence (h.nonneg q) hr).trans ?_
  have hv : Integrable (fun q => r^4 * |K q - 1|) (μ.prod μ) :=
    (h.integrable.sub (integrable_const 1)).abs.const_mul _
  rw [integral_add hv (hm.1.const_mul _),integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hm.2 (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Decouple
end
