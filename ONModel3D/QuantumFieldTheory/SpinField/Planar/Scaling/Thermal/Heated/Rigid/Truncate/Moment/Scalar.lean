module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Integration of the excess above a threshold restores an integer moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment

open Stress Stress.Fixed MeasureTheory StatisticalMechanics

variable {X Y : Observable} {x a : ℝ}

private theorem layer (p : ℕ) (hx : 0 ≤ x) (ha : x ≤ a) :
    (∫ t in Set.Icc (0:ℝ) a, t^p * max (x-t) 0) =
      x^(p+2) / (((p:ℝ)+1) * (p+2)) := by
  have hc : Continuous (fun t : ℝ => t^p * max (x-t) 0) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hx.trans ha),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 x)
      (hc.intervalIntegrable x a)]
  have h₀ : (∫ t in x..a, t^p * max (x-t) 0) = 0 := by
    rw [intervalIntegral.integral_of_le ha]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht => by
      rw [max_eq_right (sub_nonpos.mpr ht.1.le),mul_zero]
  have h₁ : (∫ t in (0:ℝ)..x, t^p * max (x-t) 0) =
      ∫ t in (0:ℝ)..x, x * t^p - t^(p+1) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hx] at ht
    rw [max_eq_left (sub_nonneg.mpr ht.2),pow_succ]
    ring
  have hm : Continuous (fun t : ℝ => x * t^p) := by fun_prop
  rw [h₀,h₁,add_zero,intervalIntegral.integral_sub
    (hm.intervalIntegrable 0 x) ((continuous_pow _).intervalIntegrable 0 x),
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,zero_pow (by omega),
    zero_pow (by omega),sub_zero,sub_zero]
  push_cast
  have : 0 < (p : ℝ)+1 := by positivity
  have : 0 < (p : ℝ)+2 := by positivity
  field_simp
  ring

private theorem integrable_layer (μ : ProbabilityMeasure (SpinConfiguration 2)) (a : ℝ) (p : ℕ)
    (hX : Continuous X) :
    Integrable (Function.uncurry fun t : ℝ => fun σ => t^p * max (|X σ|-t) 0)
      ((volume.restrict (Set.Icc 0 a)).prod μ.toMeasure) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  have hc : Continuous (Function.uncurry fun t : ℝ => fun σ => t^p * max (|X σ|-t) 0) := by
    unfold Function.uncurry
    exact (continuous_fst.pow p).mul (((hX.comp continuous_snd).abs.sub continuous_fst).max continuous_const)
  exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)

private theorem exchange (μ : ProbabilityMeasure (SpinConfiguration 2)) (p : ℕ)
    (hX : Continuous X) (hb : ∀ σ, |X σ| ≤ a) :
    (∫ t in Set.Icc (0:ℝ) a, ∫ σ, t^p * max (|X σ|-t) 0 ∂μ.toMeasure) =
      (∫ σ, |X σ|^(p+2) ∂μ.toMeasure) / (((p:ℝ)+1) * (p+2)) := by
  rw [integral_integral_swap (integrable_layer μ a p hX)]
  simp_rw [layer p (abs_nonneg _) (hb _),integral_div]

theorem interpolate {A : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (μ ν : ProbabilityMeasure (SpinConfiguration 2)) (hX : Continuous X) (hY : Continuous Y)
    (h : ∀ t : ℝ, 0 ≤ t → (∫ σ, max (|Y σ|-t) 0 ∂ν.toMeasure) ≤
      A * ∫ σ, max (|X σ|-t) 0 ∂μ.toMeasure) :
    (∫ σ, |Y σ|^p ∂ν.toMeasure) ≤ A * ∫ σ, |X σ|^p ∂μ.toMeasure := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, p = k+2 := ⟨p-2,by omega⟩
  subst p
  obtain ⟨a,ha⟩ := (IsBoundedObservable.of_continuous hX).2
  obtain ⟨b,hb⟩ := (IsBoundedObservable.of_continuous hY).2
  have hi := (integrable_layer μ (max a b) k hX).integral_prod_left
  have hj := (integrable_layer ν (max a b) k hY).integral_prod_left
  apply (div_le_div_iff_of_pos_right
    (show 0 < ((k:ℝ)+1)*(k+2) by positivity)).mp
  rw [← mul_div_assoc',← exchange μ k hX (fun σ => (ha σ).trans (le_max_left a b)),
    ← exchange ν k hY (fun σ => (hb σ).trans (le_max_right a b)),← integral_const_mul]
  refine integral_mono_ae hj (hi.const_mul A) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change (∫ σ, t^k * max (|Y σ|-t) 0 ∂ν.toMeasure) ≤
    A * ∫ σ, t^k * max (|X σ|-t) 0 ∂μ.toMeasure
  rw [integral_const_mul,integral_const_mul,mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (h t ht.1) (pow_nonneg ht.1 _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Moment
