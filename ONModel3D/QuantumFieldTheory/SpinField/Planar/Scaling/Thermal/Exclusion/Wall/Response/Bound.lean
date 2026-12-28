module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Covariance

/-! A single fixed inner cube is enough for the absolute first
moment. Use the measured transverse covariance at all larger mirrors
and transfer with exponent three. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response

open Filter MeasureTheory Critical
open NonGaussian (betaChi)
open Prediction (Probe Approx normalized normalized_bounded normalized_local)
open Stress.Fixed (prediction IsBoundedObservable gibbsAverage)
open Stress.Fixed.Construction
open Stress.Fixed.Shell (mirror Transfers)
open Stress.Fixed.Construction.Trim (clip bounded_clip clip_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t r n : ℕ}
  {X Y Z : Probe} {C D ε η : ℝ}

open Stress.Fixed (prediction_smul prediction_nonneg)
open Stress.Fixed.Shell (transfers)

theorem change_unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) :
    normalized ν n = (Unit.p ν n)⁻¹ • (⇑(Unit.U ν 0) : Probe) := by
  funext σ
  exact (inv_mul_eq_div ..).symm

theorem mean_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (ha : 0 < C)
    (hc : ∀ t r : ℕ, 0 < t → t ≤ r → (t : ℝ)^3 * Unit.p ν t ≤ C * ((r : ℝ)^3 * Unit.p ν r)) :
    ∃ H > (0 : ℝ), ∀ᶠ n : ℕ in atTop, prediction (normalized ν n) n ≤ H := by
  obtain ⟨B,hB,ht'⟩ := transfers hν ht (show 0 ≤ (3:ℝ) by norm_num)
  obtain ⟨t,ht,htr⟩ := ((eventually_gt_atTop 0).and ht').exists
  let F : Probe := Unit.U ν 0
  let K := prediction F t / Unit.p ν t
  have hp := Unit.p_pos hν t
  have hK : 0 ≤ K := div_nonneg (prediction_nonneg ..) hp.le
  have hf : IsBoundedObservable F := .of_continuous (Unit.U ν 0).continuous
  have hs : DependsOn F (box t : Set Site) := by
    intro σ τ h
    exact (div_left_inj₀ hp.ne').mp (normalized_local ν t ht h)
  refine ⟨B * (K*C + C), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*t)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' := Unit.p_pos hν n
  let M := (n:ℝ)^3 * Unit.p ν n
  have hM : 0 < M := mul_pos (pow_pos hn' _) hp'
  have hi : (t : ℝ)^3 * prediction F t ≤ K * (C * M) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc t n ht (by omega)) hK)
    rw [mul_left_comm K, show K * Unit.p ν t = prediction F t from div_mul_cancel₀ _ hp.ne']
  have hw : ∀ k : ℕ, 2*t ≤ k → k ≤ n → (k:ℝ)^3 * mirror ν F k ≤ C * M := by
    intro k hk hk'
    rw [show mirror ν F k = _ from mirror_bond hν k]
    exact (mul_le_mul_of_nonneg_left (Unit.p_antitone hν (by omega : k ≤ 2*k))
      (by positivity : 0 ≤ (k:ℝ)^3)).trans (hc k n (by omega) hk')
  have hu := htr n hn F hf hs (C*M) (by positivity)
    (fun k hk hk' => by simpa only [Real.rpow_ofNat] using hw k hk hk')
  rw [Real.rpow_ofNat,Real.rpow_ofNat] at hu
  rw [change_unit, prediction_smul, abs_of_pos (inv_pos.mpr hp'), inv_mul_eq_div,
    div_le_iff₀ hp']
  apply le_of_mul_le_mul_left _ (pow_pos hn' 3)
  refine hu.trans ((mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) hB.le).trans_eq ?_)
  unfold M
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response
