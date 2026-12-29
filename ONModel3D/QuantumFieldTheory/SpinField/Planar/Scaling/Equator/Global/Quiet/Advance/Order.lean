module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Change.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
import UniqueCFT.Entropy.Repair.Bounds
import Mathlib.Tactic.Linarith

/-! The signed aperture order is preserved by testing at the same radii
and then averaging over a common angular interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Set Real MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry (Observed)
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Loop.Probe

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}

private theorem lift_observed {μ : Measure (ℝ × ℝ)} {σ : Measure ℝ} [IsFiniteMeasure σ]
    {f : ℝ × ℝ → ℝ} (hf : Observed μ f) :
    Observed (μ.prod σ) (fun z => f z.1) := by
  obtain ⟨C,hC⟩ := hf.bounded
  exact ⟨hf.measurable.comp measurable_fst,C,Measure.quasiMeasurePreserving_fst.ae hC⟩

theorem transfer_joint (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (T s : ℝ)
    (σ : Measure ℝ) [IsFiniteMeasure σ] {b : (ℝ × ℝ) × ℝ → ℝ} (hb : Measurable b)
    (hb' : ∀ᵐ z ∂(product ρ T).prod σ, b z ∈ Ioc 0 (1/16:ℝ)) :
    Observed ((product ρ T).prod σ)
      (fun z => transfer (entropy ν) (b z) (inner s z.1) (scale s z.1)) := by
  let μ := (product ρ T).prod σ
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 := hρ.mono fun _ h => ⟨lt_trans (by norm_num : (1/2:ℝ) < 1) h.1,h.2⟩
  have hr := lift_observed (σ := σ) (observed_scale ρ T s)
  have hR := lift_observed (σ := σ) (observed_inner hρ' T s)
  have hr' (z : (ℝ × ℝ) × ℝ) : 0 < scale s z.1 := exp_pos _
  have hR' : ∀ᵐ z ∂μ, 0 < inner s z.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((supports hρ T).mono fun z hz => show 0 < inner s z from
        mul_pos (zero_lt_one.trans hz.2.1) (exp_pos (s + z.1)))
  let radius (z : (ℝ × ℝ) × ℝ) := exp (log (inner s z.1))
  have hrad' (z : (ℝ × ℝ) × ℝ) : 0 < radius z := exp_pos _
  have he : ∀ᵐ z ∂μ, radius z = inner s z.1 := hR'.mono fun _ hz => exp_log hz
  have hrad : Observed μ radius := by
    obtain ⟨C,hC⟩ := hR.bounded
    exact ⟨measurable_exp.comp (measurable_log.comp hR.measurable),C,
      (he.and hC).mono fun _ h => by rw [h.1]; exact h.2⟩
  have hs := Plane.strip hν
  obtain ⟨_,_,C,hC⟩ := Loop.Time.force_data hν
  have hforce := hC.observed hr hrad hb hr' hrad' hb'
  have hd := ((hs.observed_disk hr hr').add (hs.observed_disk hrad hrad')).half
  have ht := (Observed.const μ 2).mul (hd.add ((Observed.const μ π).mul hforce))
  have hm := (Loop.Radial.measurable hs).comp
    (((measurable_log.comp hr.measurable).prodMk (measurable_log.comp hR.measurable)).prodMk hb)
  obtain ⟨K,hK⟩ := ht.bounded
  refine ⟨measurable_const.mul hm,K,?_⟩
  filter_upwards [hR',he,hK] with z hz hzr hk
  simpa only [hzr,transfer,Loop.Radial.endpoint,loopProfile,diskLog,exp_log hz,
    exp_log (hr' z),mul_assoc] using hk

theorem integrate (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    {w a : ℝ} (hw : w ∈ Ioc 0 (1/64:ℝ)) (ha : a ∈ Ioc 0 (w/2))
    (h : ∀ b ∈ Icc w (2*w), ∀ R r, 0 < R → 0 < r →
      shoulders (entropy ν) (2*b) a R r - shoulders (entropy ν) b a R r ∈
        Icc (shoulders (entropy ν) (2*b) (w/2) R r -
          shoulders (entropy ν) b (w/2) R r -
          (transfer (entropy ν) (2*b) R r - transfer (entropy ν) b R r))
          (transfer (entropy ν) (2*b) R r - transfer (entropy ν) b R r))
    (T s : ℝ) (n : ℕ) :
    caps (entropy ν) ρ T n s (2*w) a - caps (entropy ν) ρ T n s w a ∈
      Icc (caps (entropy ν) ρ T n s (2*w) (w/2) - caps (entropy ν) ρ T n s w (w/2) -
        (value (entropy ν) ρ T n s (2*w) - value (entropy ν) ρ T n s w))
        (value (entropy ν) ρ T n s (2*w) - value (entropy ν) ρ T n s w) := by
  let σ := volume.restrict (Ioc w (2*w))
  let μ := (product ρ T).prod σ
  let sample (F : ℝ → ℝ → ℝ → ℝ) (k : ℝ) (z : (ℝ × ℝ) × ℝ) :=
    F (k*z.2) (inner s z.1) (scale s z.1)
  let weight (z : (ℝ × ℝ) × ℝ) := Potential.cutoff T n z.1.1
  have hweight : Observed μ weight := by
    refine ⟨(Potential.cutoff_smooth T n).continuous.measurable.comp
      measurable_fst.fst,1,.of_forall fun z => ?_⟩
    exact (abs_of_nonneg (Potential.cutoff_range T n z.1.1).1).trans_le
      (Potential.cutoff_range T n z.1.1).2
  have hρ' : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2 := hρ.mono fun _ h => ⟨lt_trans (by norm_num : (1/2:ℝ) < 1) h.1,h.2⟩
  have hangle : ∀ᵐ z ∂μ, z.2 ∈ Ioc w (2*w) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hR : ∀ᵐ z ∂μ, 0 < inner s z.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      ((supports hρ T).mono fun z hz => show 0 < inner s z from
        mul_pos (zero_lt_one.trans hz.2.1) (exp_pos (s + z.1)))
  let cap (v b R r : ℝ) := shoulders (entropy ν) b v R r
  let endpoint := transfer (entropy ν)
  have hc (v : ℝ) (hv : 0 ≤ v) (k : ℝ) : Observed μ (sample (cap v) k) :=
    shoulders_joint (Plane.strip hν) hρ' hv T s k σ
  have he (k : ℝ) (hk : k = 1 ∨ k = 2) : Observed μ (sample endpoint k) := by
    apply transfer_joint hν hρ T s σ (measurable_snd.const_mul k)
    filter_upwards [hangle] with z hz
    rcases hk with rfl | rfl
    · exact ⟨by linarith only [hz.1,hw.1],by linarith only [hz.2,hw.2]⟩
    · exact ⟨by linarith only [hz.1,hw.1],by linarith only [hz.2,hw.2]⟩
  have average (F : ℝ → ℝ → ℝ → ℝ) (k : ℝ) (hf : Observed μ (sample F k)) :
      dyadic (fun b => test ρ T n s (F (k*b))) w =
        (∫ z, weight z * sample F k z ∂μ)/w := by
    unfold dyadic
    rw [intervalIntegral.integral_of_le (by linarith only [hw.1] : w ≤ 2*w)]
    congr 1
    exact (integral_prod_symm _ (hweight.mul hf).integrable).symm
  let weighted (F : ℝ → ℝ → ℝ → ℝ) (k : ℝ) (z : (ℝ × ℝ) × ℝ) :=
    weight z * sample F k z
  have hca₂ : Integrable (weighted (cap a) 2) μ := (hweight.mul (hc a ha.1.le 2)).integrable
  have hca₁ : Integrable (weighted (cap a) 1) μ := (hweight.mul (hc a ha.1.le 1)).integrable
  have hcu₂ : Integrable (weighted (cap (w/2)) 2) μ :=
    (hweight.mul (hc (w/2) (half_pos hw.1).le 2)).integrable
  have hcu₁ : Integrable (weighted (cap (w/2)) 1) μ :=
    (hweight.mul (hc (w/2) (half_pos hw.1).le 1)).integrable
  have he₂ : Integrable (weighted endpoint 2) μ := (hweight.mul (he 2 (Or.inr rfl))).integrable
  have he₁ : Integrable (weighted endpoint 1) μ := (hweight.mul (he 1 (Or.inl rfl))).integrable
  have lower :
      (∫ z, ((weighted (cap (w/2)) 2 - weighted (cap (w/2)) 1) -
        (weighted endpoint 2 - weighted endpoint 1)) z ∂μ) ≤
      ∫ z, (weighted (cap a) 2 - weighted (cap a) 1) z ∂μ := by
    apply integral_mono_ae ((hcu₂.sub hcu₁).sub (he₂.sub he₁)) (hca₂.sub hca₁)
    filter_upwards [hangle,hR] with z hz hzR
    have hz' := h z.2 (Ioc_subset_Icc_self hz) (inner s z.1) (scale s z.1) hzR (exp_pos _)
    simpa only [Pi.sub_apply,weighted,← mul_sub,weight,sample,cap,endpoint,one_mul] using
      mul_le_mul_of_nonneg_left hz'.1 (Potential.cutoff_range T n z.1.1).1
  have upper :
      (∫ z, (weighted (cap a) 2 - weighted (cap a) 1) z ∂μ) ≤
      ∫ z, (weighted endpoint 2 - weighted endpoint 1) z ∂μ := by
    apply integral_mono_ae (hca₂.sub hca₁) (he₂.sub he₁)
    filter_upwards [hangle,hR] with z hz hzR
    have hz' := h z.2 (Ioc_subset_Icc_self hz) (inner s z.1) (scale s z.1) hzR (exp_pos _)
    simpa only [Pi.sub_apply,weighted,← mul_sub,weight,sample,cap,endpoint,one_mul] using
      mul_le_mul_of_nonneg_left hz'.2 (Potential.cutoff_range T n z.1.1).1
  rw [integral_sub' (hcu₂.sub hcu₁) (he₂.sub he₁),
    integral_sub' hcu₂ hcu₁,integral_sub' he₂ he₁,integral_sub' hca₂ hca₁] at lower
  rw [integral_sub' hca₂ hca₁,integral_sub' he₂ he₁] at upper
  unfold caps value
  rw [dyadic_double (fun b => test ρ T n s (shoulders (entropy ν) b a)),
    dyadic_double (fun b => test ρ T n s (shoulders (entropy ν) b (w/2))),
    dyadic_double (fun b => test ρ T n s (transfer (entropy ν) b))]
  have hc₁ (v : ℝ) (hv : 0 ≤ v) :=
    show dyadic (fun b => test ρ T n s (cap v b)) w =
      (∫ z, weight z * sample (cap v) 1 z ∂μ)/w from
    by simpa only [one_mul] using average (cap v) 1 (hc v hv 1)
  have he₁' : dyadic (fun b => test ρ T n s (endpoint b)) w =
      (∫ z, weight z * sample endpoint 1 z ∂μ)/w := by
    simpa only [one_mul] using average endpoint 1 (he 1 (Or.inl rfl))
  rw [average (cap a) 2 (hc a ha.1.le 2), hc₁ a ha.1.le,
    average (cap (w/2)) 2 (hc (w/2) (half_pos hw.1).le 2), hc₁ (w/2) (half_pos hw.1).le,
    average endpoint 2 (he 2 (Or.inr rfl)), he₁']
  simp only [← sub_div]
  exact ⟨div_le_div_of_nonneg_right lower hw.1.le,div_le_div_of_nonneg_right upper hw.1.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
