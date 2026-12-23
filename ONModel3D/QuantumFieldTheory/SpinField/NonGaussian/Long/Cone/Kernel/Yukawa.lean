module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel.Green
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Growth
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-! A positive mixture of Yukawa kernels with a subcubic singularity is a Green kernel after setting its value at the origin to infinity. This applies to the magnetic profile of every joint harmonic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel

open MeasureTheory Set Metric Filter
open Harmonic.Spectrum (Yukawa)
open Harmonic.Pair (axisPoint)
open scoped ENNReal Topology

variable {G : QFTInfra.Foundation.Point 2 → ℝ} {μ : Measure ℝ} {α C γ t : ℝ} {x : Space}

/-- A multiple of the profile, infinite at the origin. -/
def lift (α : ℝ) (G : QFTInfra.Foundation.Point 2 → ℝ) (x : Space) : ℝ≥0∞ :=
  if x = 0 then ∞ else ENNReal.ofReal (α * G (WithLp.ofLp x))

theorem lift_eq (hG : Yukawa G μ) (hx : x ≠ 0) :
    lift α G x = ENNReal.ofReal (α * ((∫ m, Real.exp (-(‖x‖*m)) ∂μ) / ‖x‖)) := by
  rw [lift,ite_eq_right hx,hG.radial,← hG.axis _ (norm_pos_iff.mpr hx)]
  rfl

theorem profile_continuous (hG : Yukawa G μ) (ht : 0 < t) :
    ContinuousAt (fun s => (∫ m, Real.exp (-(s*m)) ∂μ) / s) t := by
  refine ContinuousAt.div ?_ continuousAt_id ht.ne'
  refine continuousAt_of_dominated (bound := fun m => Real.exp (-(t/2*m)))
    (Eventually.of_forall fun s => (by fun_prop)) ?_ (hG.integrable _ (half_pos ht))
    (ae_of_all _ fun m => by fun_prop)
  filter_upwards [lt_mem_nhds (half_lt_self ht)] with s hs
  filter_upwards [hG.nonneg] with m hm
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs.le hm))

theorem profile_pos (hG : Yukawa G μ) (hμ : μ ≠ 0) (ht : 0 < t) :
    0 < (∫ m, Real.exp (-(t*m)) ∂μ) / t := by
  refine div_pos ?_ ht
  have : NeZero μ := ⟨hμ⟩
  exact integral_exp_pos (hG.integrable t ht)

private theorem singular (C : ℝ) (hγ : γ < 3) :
    (∫⁻ x : Space in ball 0 1, ENNReal.ofReal (C * ‖x‖^(-γ))) ≠ ∞ := by
  let f : ℝ → ℝ := (Iio 1).indicator fun r => C * r^(-γ)
  have hd : Module.finrank ℝ Space = 3 := by simp
  have hf : Integrable (fun x : Space => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar volume (f := f),hd]
    have hi : IntegrableOn (fun r : ℝ => C * r^(2-γ)) (Ioc 0 1) := by
      have hk := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
        (show -1 < 2-γ by linarith)
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hk).const_mul C
    have hj : IntegrableOn (fun r : ℝ => (Ioc (0:ℝ) 1).indicator (fun r => C * r^(2-γ)) r) (Ioi 0) :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn
    refine hj.congr_fun_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae ((countable_singleton (1:ℝ)).ae_notMem volume)] with r hr h₁
    have hr' : (0:ℝ) < r := hr
    by_cases h : r < 1
    · simp only [f,indicator_of_mem (show r ∈ Iio 1 from h),
        indicator_of_mem (show r ∈ Ioc 0 1 from ⟨hr',h.le⟩),smul_eq_mul]
      rw [show (2:ℝ)-γ = 2+(-γ) by ring,Real.rpow_add hr',Real.rpow_two]
      ring
    · have h₂ : ¬ r ∈ Ioc (0:ℝ) 1 := fun hh => h (lt_of_le_of_ne hh.2 h₁)
      simp only [f,indicator_of_notMem (show r ∉ Iio 1 from h),indicator_of_notMem h₂,smul_zero]
  have hn := hf.lintegral_lt_top.ne
  refine ne_top_of_le_ne_top hn ?_
  rw [← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ ball (0:Space) 1
  · rw [indicator_of_mem hx]
    simp only [f,indicator_of_mem (show ‖x‖ ∈ Iio 1 from mem_ball_zero_iff.mp hx),le_refl]
  · rw [indicator_of_notMem hx]; exact zero_le

/-- The Yukawa mixture as a Green kernel. -/
theorem Yukawa.green (hG : Yukawa G μ) (hμ : μ ≠ 0) (hα : 0 < α) (hγ : γ < 3)
    (hg : ∀ t, 0 < t → t ≤ 1 → G (axisPoint t) ≤ C * t^(-γ)) : Green (lift α G) := by
  have hdil (c : ℝ) (hc : 1 ≤ c) (x : Space) :
      lift α G (c•x) ≤ (ENNReal.ofReal c)⁻¹ * lift α G x := by
    have hp := zero_lt_one.trans_le hc
    rcases eq_or_ne x 0 with rfl|hx
    · rw [smul_zero,lift,ite_eq_left rfl,ENNReal.mul_top (by simp)]
    have hn := norm_pos_iff.mpr hx
    have hcn : ‖c•x‖ = c*‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hp.le]
    rw [lift_eq hG (smul_ne_zero hp.ne' hx),lift_eq hG hx,← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_mul (inv_pos.mpr hp).le,hcn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hi : (∫ m, Real.exp (-(c*‖x‖*m)) ∂μ) ≤ ∫ m, Real.exp (-(‖x‖*m)) ∂μ := by
      refine integral_mono_ae (hG.integrable _ (by positivity)) (hG.integrable _ hn) ?_
      filter_upwards [hG.nonneg] with m hm
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hn.le hc) hm))
    calc α * ((∫ m, Real.exp (-(c*‖x‖*m)) ∂μ)/(c*‖x‖)) ≤
          α * ((∫ m, Real.exp (-(‖x‖*m)) ∂μ)/(c*‖x‖)) := by gcongr
      _ = _ := by field_simp
  have hpos (x : Space) : lift α G x ≠ 0 := by
    rcases eq_or_ne x 0 with rfl|hx
    · rw [lift,ite_eq_left rfl]; exact ENNReal.top_ne_zero
    · rw [lift_eq hG hx]
      exact (ENNReal.ofReal_pos.mpr (mul_pos hα (profile_pos hG hμ (norm_pos_iff.mpr hx)))).ne'
  have hfin (x : Space) (hx : x ≠ 0) : lift α G x ≠ ∞ := by
    rw [lift_eq hG hx]; exact ENNReal.ofReal_ne_top
  have hrad (x y : Space) (hxy : ‖x‖ = ‖y‖) : lift α G x = lift α G y := by
    rcases eq_or_ne x 0 with rfl|hx
    · rw [norm_eq_zero.mp (hxy.symm.trans norm_zero)]
    · have hy : y ≠ 0 := norm_pos_iff.mp (hxy ▸ norm_pos_iff.mpr hx)
      rw [lift_eq hG hx,lift_eq hG hy,hxy]
  refine ⟨ite_eq_left rfl,hfin,hpos,continuous_iff_continuousAt.mpr fun x => ?_,hrad,hdil,?_⟩
  · rcases eq_or_ne x 0 with rfl|hx
    · obtain ⟨e,he⟩ := exists_norm_eq Space (zero_le_one (α := ℝ))
      have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
      have ht : Tendsto (fun x : Space => (ENNReal.ofReal ‖x‖)⁻¹ * lift α G e) (𝓝 0) (𝓝 ∞) := by
        have hi : Tendsto (fun x : Space => (ENNReal.ofReal ‖x‖)⁻¹) (𝓝 0) (𝓝 ∞) := by
          have hk : Tendsto (fun x : Space => ENNReal.ofReal ‖x‖) (𝓝 0) (𝓝 0) := by
            have hq : Continuous fun x : Space => ENNReal.ofReal ‖x‖ :=
              ENNReal.continuous_ofReal.comp continuous_norm
            simpa using hq.tendsto 0
          simpa using hk.inv
        have hm := ENNReal.Tendsto.mul_const (b := lift α G e) hi (.inr (hfin e he0))
        rwa [ENNReal.top_mul (hpos e)] at hm
      rw [ContinuousAt,lift,ite_eq_left rfl]
      refine tendsto_nhds_top_mono ht ?_
      filter_upwards [ball_mem_nhds (0:Space) one_pos] with y hy
      rcases eq_or_ne y 0 with rfl|hy0
      · rw [show lift α G 0 = ∞ from ite_eq_left rfl]; exact le_top
      have hn := norm_pos_iff.mpr hy0
      have hk := hdil ‖y‖⁻¹ ((one_le_inv₀ hn).mpr (mem_ball_zero_iff.mp hy).le) y
      rw [hrad _ e (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne',he]),
        ENNReal.ofReal_inv_of_pos hn,inv_inv] at hk
      rw [← ENNReal.div_eq_inv_mul]
      exact ENNReal.div_le_of_le_mul' hk
    · have hc : ContinuousAt (fun y : Space =>
          ENNReal.ofReal (α * ((∫ m, Real.exp (-(‖y‖*m)) ∂μ) / ‖y‖))) x :=
        ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
          ((profile_continuous hG (norm_pos_iff.mpr hx)).comp continuous_norm.continuousAt))
      refine hc.congr ?_
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact (lift_eq hG hy).symm
  · refine ne_top_of_le_ne_top (singular (α*C) hγ) ?_
    refine setLIntegral_mono_ae' measurableSet_ball ?_
    filter_upwards [(countable_singleton (0:Space)).ae_notMem volume] with x hx hb
    rw [lift_eq hG hx,mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hα.le)
    rw [← hG.axis _ (norm_pos_iff.mpr hx)]
    exact hg _ (norm_pos_iff.mpr hx) (mem_ball_zero_iff.mp hb).le

open Harmonic

/-- The magnetic profile of a joint harmonic limit is a Green kernel. -/
theorem magnetic_green {ι : Type*} {f : Filter ι} [f.NeBot] {v : ι → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} (h : Limit.Joint ν η f v) (hη : 0 < η)
    (hη' : η < 1/8) (hα : 0 < α) : Green (lift α (Pair.profile ν f v .magnetic)) := by
  obtain ⟨μ,hG,_⟩ := Spectrum.representation h hη hη' .magnetic
  obtain ⟨A,_,hA⟩ := Pair.powers h
  have hn (t : ℝ) (ht : 0 < t) : ‖axisPoint t‖ = t := by
    rw [axisPoint,Pi.norm_single,Real.norm_of_nonneg ht.le]
  have h₀ (t : ℝ) (ht : 0 < t) : axisPoint t ≠ 0 := norm_pos_iff.mp (by rwa [hn t ht])
  have hμ : μ ≠ 0 := by
    rintro rfl
    have hp := Pair.profile_pos h .magnetic (h₀ 1 one_pos)
    rw [hG.axis 1 one_pos,integral_zero_measure,zero_div] at hp
    exact hp.false
  refine Yukawa.green hG hμ hα (C := A) (γ := Long.Profile.gain η)
    ((Long.Profile.gain_lt hη).trans (by norm_num)) fun t ht ht' => ?_
  have hk := (hA _ (h₀ t ht) (by rwa [hn t ht])).1
  rwa [hn t ht] at hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Kernel
end
