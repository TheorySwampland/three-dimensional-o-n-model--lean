module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Column
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Test the mixed-radius endpoint over the same angle and time
variables. The time cutoff supplies its mass to every angle cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Geometry (Observed)
open NonGaussian (betaChi)
open Plane (entropy)
open Potential (cutoff cutoff_range cutoff_smooth)
open Loop Loop.Probe Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {T p x c w A B s q : ℝ}

theorem value_bound (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2)
    (hT : 0 < T) (hp : p ∈ Ioc (0:ℝ) (1/384)) (hx : exp x ≤ 1/16)
    (hc : 0 < c) (hw : w ∈ Icc (c*exp x) (exp x/32)) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (he : ∀ b ∈ Icc w (2*w), ∀ R r, 0 < r → r < R → R < 2*r →
      s ≤ log r → log r ≤ s+T → |transfer (entropy ν) b R r - 2*q| ≤
        A + B*((∫ u in (0:ℝ)..(T+2), Time.work (entropy ν) b (s+u)) +
          (∫ u in (0:ℝ)..(T+2), Time.work (entropy ν) (2*b) (s+u)))) (n : ℕ) :
    |value (entropy ν) ρ T n s w - Ratio.mass T n*(2*q)| ≤ Ratio.mass T n*
      (A + B*(2*(1/c/p)*(∫ u in (0:ℝ)..(T+2), Fixed.motion (entropy ν) p x (s+u)))) := by
  let S := entropy ν
  let μ₀ := product ρ T
  let σ := volume.restrict (Ioc w (2*w))
  let μ := μ₀.prod σ
  let m := Ratio.mass T n
  let weight (z : ℝ × ℝ) := cutoff T n z.1
  let F (z : (ℝ × ℝ) × ℝ) := transfer S z.2 (inner s z.1) (scale s z.1)
  let J (k b : ℝ) := ∫ u in (0:ℝ)..(T+2), Time.work S (k*b) (s+u)
  let G (b : ℝ) := A+B*(J 1 b+J 2 b)
  let M := ∫ u in (0:ℝ)..(T+2), Fixed.motion S p x (s+u)
  have hw₀ : 0 < w := (mul_pos hc (exp_pos x)).trans_le hw.1
  have hww : w ≤ 2*w := by linarith only [hw₀]
  have hT₂ : 0 < T+2 := by linarith only [hT]
  have hangle : ∀ᵐ z ∂μ, z.2 ∈ Ioc w (2*w) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  have hlabels : ∀ᵐ z ∂μ, z.1 ∈ Icc 0 T ×ˢ Ioo (1:ℝ) 2 :=
    Measure.quasiMeasurePreserving_fst.ae (supports hρ T)
  have hF : Observed μ F := by
    apply transfer_joint hν hρ T s σ measurable_snd
    filter_upwards [hangle] with z hz
    exact ⟨hw₀.trans hz.1,by linarith only [hz.2,hw.2,hx]⟩
  have hweight0 : Observed μ₀ weight := by
    refine ⟨(cutoff_smooth T n).continuous.measurable.comp measurable_fst,1,?_⟩
    exact .of_forall fun z => (abs_of_nonneg (cutoff_range T n z.1).1).trans_le
      (cutoff_range T n z.1).2
  have hweight : Observed μ (fun z => weight z.1) := by
    obtain ⟨K,hK⟩ := hweight0.bounded
    exact ⟨hweight0.measurable.comp measurable_fst,K,Measure.quasiMeasurePreserving_fst.ae hK⟩
  have hm : 0 ≤ m := intervalIntegral.integral_nonneg hT.le
    (fun u _ => (cutoff_range T n u).1)
  have hmass : (∫ z, weight z ∂μ₀) = m := by
    change (∫ z, cutoff T n z.1 ∂product ρ T) = _
    rw [product,integral_fun_fst (cutoff T n),probReal_univ,one_smul,
      ← intervalIntegral.integral_of_le hT.le]
    rfl
  have hvalue : value S ρ T n s w = (∫ z, weight z.1 * F z ∂μ)/w := by
    rw [value,dyadic,intervalIntegral.integral_of_le hww]
    congr 1
    exact (integral_prod_symm _ (hweight.mul hF).integrable).symm
  have hconstant : (∫ z, weight z.1 * (2*q) ∂μ) = m*(2*q)*w := by
    change (∫ z, weight z.1 * (fun _ : ℝ => 2*q) z.2 ∂μ₀.prod σ) = _
    rw [integral_prod_mul weight (fun _ : ℝ => 2*q),hmass,
      ← intervalIntegral.integral_of_le hww,intervalIntegral.integral_const,smul_eq_mul]
    ring
  have hdiff : value S ρ T n s w - m*(2*q) = (∫ z, weight z.1 * (F z-2*q) ∂μ)/w := by
    rw [hvalue]
    simp_rw [mul_sub]
    rw [integral_sub (hweight.mul hF).integrable (hweight0.integrable.mul_prod
      (integrable_const (2*q) (μ := σ))),hconstant,sub_div,mul_div_cancel_right₀ _ hw₀.ne']
  have hJ (k : ℝ) (hk : k ∈ Icc (1:ℝ) 2) :
      IntervalIntegrable (J k) volume w (2*w) ∧ dyadic (J k) w ≤ (1/c/p)*M :=
    window hν hp hx hc hw hk hT₂ s
  obtain ⟨hJ₁,hJ₁'⟩ := hJ 1 (by norm_num)
  obtain ⟨hJ₂,hJ₂'⟩ := hJ 2 (by norm_num)
  have hG : IntervalIntegrable G volume w (2*w) :=
    intervalIntegrable_const.add ((hJ₁.add hJ₂).const_mul B)
  have hdom : ∀ᵐ z ∂μ, ‖weight z.1 * (F z-2*q)‖ ≤ weight z.1 * G z.2 := by
    filter_upwards [hangle,hlabels] with z hz hlabel
    have hr : 0 < scale s z.1 := exp_pos _
    have hl : scale s z.1 < inner s z.1 := by
      simpa only [Probe.inner,one_mul] using mul_lt_mul_of_pos_right hlabel.2.1 hr
    have hu : inner s z.1 < 2*scale s z.1 := mul_lt_mul_of_pos_right hlabel.2.2 hr
    have htimeL : s ≤ log (scale s z.1) := by
      rw [scale,log_exp]
      exact le_add_of_nonneg_right hlabel.1.1
    have htimeU : log (scale s z.1) ≤ s+T := by
      rw [scale,log_exp]
      exact add_le_add le_rfl hlabel.1.2
    have h := he z.2 (Ioc_subset_Icc_self hz) (inner s z.1) (scale s z.1) hr hl hu htimeL htimeU
    have hpoint : |F z-2*q| ≤ G z.2 := by simpa only [F,G,J,one_mul] using h
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cutoff_range T n z.1.1).1]
    exact mul_le_mul_of_nonneg_left hpoint (cutoff_range T n z.1.1).1
  have herror : |∫ z, weight z.1 * (F z-2*q) ∂μ| ≤ ∫ z, weight z.1 * G z.2 ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (hweight0.integrable.mul_prod hG.1) hdom
  have havg : (∫ b, G b ∂σ)/w ≤ A+B*(2*(1/c/p)*M) := by
    rw [← intervalIntegral.integral_of_le hww]
    change (∫ b in w..2*w, A+B*(J 1 b+J 2 b))/w ≤ _
    rw [intervalIntegral.integral_add intervalIntegrable_const ((hJ₁.add hJ₂).const_mul B),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_add hJ₁ hJ₂,
      intervalIntegral.integral_const,smul_eq_mul,
      show 2*w-w = w by ring,add_div,mul_div_cancel_left₀ _ hw₀.ne',mul_div_assoc,add_div]
    change A+B*(dyadic (J 1) w + dyadic (J 2) w) ≤ _
    have hsum : dyadic (J 1) w + dyadic (J 2) w ≤ 2*(1/c/p)*M :=
      (add_le_add hJ₁' hJ₂').trans_eq (by ring)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB)
  rw [hdiff,abs_div,abs_of_pos hw₀]
  refine (div_le_div_of_nonneg_right herror hw₀.le).trans ?_
  rw [integral_prod_mul weight G,hmass,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left havg hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Change
