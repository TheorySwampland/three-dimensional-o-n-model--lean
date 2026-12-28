module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Lower
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Range.Record

/-! In the reverse direction a common hit and an ordinary upper
power p bound the logarithmic loss of the charge ratio by 2p−3
per dyadic step. The sliding estimate alone gives linear loss. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Qualification (amplitude)
open Critical.Drop (axial)
open Critical (slidingConstant pointDecayConstant pointDecayConstant_pos)
open Return (Active)
open Ratio (value value_pos)

variable {D c C p B : ℝ}

/-- The bounded separation part only needs the order-two history
of the second harmonic. -/
theorem Meeting.reverse_dyadic (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hp : 3/2 ≤ p) (hu : Upper D p B) :
    ∃ M : ℝ, ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ i j : ℕ,
      i ≤ j → (2:ℝ)^j * m β ≤ D →
      logRatio β i - logRatio β j ≤ (2*p-3) * ((j:ℝ)-i) + M := by
  obtain ⟨K,hK,hreg⟩ := h.regular_two hc hd
  let A := 2*B + (5 * Real.logb 2 h.K + 2 * (Real.logb 2 pointDecayConstant - Real.logb 2 c))
  refine ⟨max A (Real.logb 2 K + 2*h.L),fun β hb i j hij hw => ?_⟩
  rcases le_or_gt (i+h.L) j with hj|hj
  · have hs := le_max_left A (Real.logb 2 K + 2*h.L)
    unfold A at *
    linarith only [hs,h.gain hc hd hb hj hw,hu β hb i j hij hw]
  have hν := Active.of_mem (in_band hb)
  have ha := Long.Range.regular_log hν.amplitude_pos (zero_lt_one.trans_le hK)
    (hreg β hb j hw) hij
  have hx := free_axial_pos (in_band hb).1
  have hg := Real.logb_le_logb_of_le one_lt_two (hx _)
    (hν.regular.axial_antitone (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hij))
  have hi : (j:ℝ) ≤ i + (h.L:ℝ) := by exact_mod_cast hj.le
  have hz := mul_nonneg (by linarith only [hp] : 0 ≤ 2*p-3)
    (sub_nonneg.mpr (Nat.cast_le.mpr hij : (i:ℝ) ≤ j))
  unfold Budget.dyadicLog at ha
  unfold logRatio relative
  rw [Real.logb_div (hν.amplitude_pos _).ne' (hx _).ne',
    Real.logb_div (hν.amplitude_pos _).ne' (hx _).ne']
  linarith only [ha,hg,hi,hz,le_max_right A (Real.logb 2 K + 2*h.L)]

namespace Ratio

private theorem round_outer (hC : 1 ≤ C) :
    ∃ F > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ j R : ℕ,
      2^j ≤ R → R ≤ 2 * 2^j →
      Charge.Regular (amplitude (XY.freeState β)) (-(2:ℝ)) C (2^j) →
      relative β j ≤ F * value β R := by
  obtain ⟨a,ha,he⟩ := Return.Patch.amplitude_multiple 2 hC 2
  let b := axial (XY.freeState (betaChi/2)) 2 ^ 2
  have hb : 0 < b := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  refine ⟨max a⁻¹ b⁻¹,(inv_pos.mpr ha).trans_le (le_max_left _ _),fun β ht j R hr hR hreg => ?_⟩
  have hβ := in_band ht
  have hν := Active.of_mem hβ
  have hq : amplitude (XY.freeState β) (2^j) ≤ max a⁻¹ b⁻¹ * amplitude (XY.freeState β) R := by
    rcases eq_zero_or_pos j with rfl | hj
    · have hl : b ≤ amplitude (XY.freeState β) R := floor ht (by simpa only [pow_zero,mul_one] using hR)
      exact (amplitude_le_one hβ.1.le _).trans
        ((inv_mul_cancel₀ hb.ne').symm.le.trans
          (mul_le_mul (le_max_right _ _) hl hb.le ((inv_pos.mpr ha).le.trans (le_max_left ..))))
    · have hl := (he hν j hj hreg).trans (hν.amplitude_antitone hR)
      exact ((le_inv_mul_iff₀ ha).mpr hl).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (hν.amplitude_pos _).le)
  rw [relative,value,← mul_div_assoc]
  exact div_le_div₀ ((hν.amplitude_pos _).le.trans hq) hq
    (free_axial_pos hβ.1 _) (hν.regular.axial_antitone hr)

end Ratio

theorem Meeting.reverse_power (h : Meeting D) (hc : 0 < c) (hd : Density D c)
    (hp : 3/2 ≤ p) (hu : Upper D p B) :
    ∃ Q > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ,
      1 ≤ r → r ≤ R → (R:ℝ) * m β ≤ D →
      value β r ≤ Q * ((R:ℝ)/r)^(2*p-3) * value β R := by
  obtain ⟨M,hM⟩ := h.reverse_dyadic hc hd hp hu
  obtain ⟨C,hC,hreg⟩ := h.regular_two hc hd
  obtain ⟨F,hF,hf⟩ := Ratio.round_outer hC
  let L := pointDecayConstant * 2^3 / c
  have hP := pointDecayConstant_pos
  have hL : 0 < L := by unfold L; positivity
  let A := Real.logb 2 L + Real.logb 2 F + M + (2*p-3)
  refine ⟨(2:ℝ)^A,by positivity,fun β hb r R hr hrR hw => ?_⟩
  have hβ := in_band hb
  have hv := value_pos hβ.1
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hr.trans hrR)
  have hδ : 0 ≤ 2*p-3 := by linarith
  have hz := dyadic_window hβ (hr.trans hrR) hw
  have h₁ := hM β hb _ _ (Nat.log_mono_right hrR) hz
  have h₂ := Real.logb_le_logb_of_le one_lt_two (hv r)
    (Ratio.nearby hc hd hb (one_le_pow₀ one_le_two)
      (Nat.pow_log_le_self 2 (by omega : r ≠ 0))
      (by rw [← pow_succ']; exact (Nat.lt_pow_succ_log_self (by decide) r).le)
      (window_mono hβ hrR hw))
  have h₃ := Real.logb_le_logb_of_le one_lt_two (relative_pos hβ.1 _)
    (hf β hb _ R (Nat.pow_log_le_self 2 (by omega : R ≠ 0))
      (by rw [← pow_succ']; exact (Nat.lt_pow_succ_log_self (by decide) R).le)
      (hreg β hb _ hz))
  rw [Real.logb_mul hL.ne' (hv _).ne'] at h₂
  rw [Real.logb_mul hF.ne' (hv _).ne'] at h₃
  change Real.logb 2 (value β r) ≤ Real.logb 2 L + logRatio β (Nat.log 2 r) at h₂
  change logRatio β (Nat.log 2 R) ≤ Real.logb 2 F + Real.logb 2 (value β R) at h₃
  apply (Real.logb_le_logb one_lt_two (hv r) (mul_pos (by positivity) (hv R))).mp
  rw [Real.logb_mul (by positivity) (hv _).ne',Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow two_pos (by norm_num),Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div hR'.ne' hr'.ne']
  unfold A
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (round_bound hβ hr).2.1 hδ,
    mul_le_mul_of_nonneg_left (round_bound hβ (hr.trans hrR)).1 hδ]

/-- The ratio cannot decrease faster than the inverse radius, even
before the strict power improvement in either direction. -/
theorem Meeting.ratio_reverse (h : Meeting D) (hc : 0 < c) (hd : Density D c) :
    ∃ Q > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ,
      1 ≤ r → r ≤ R → (R:ℝ) * m β ≤ D → value β r ≤ Q * ((R:ℝ)/r) * value β R := by
  have hu : Upper D 2 (Real.logb 2 slidingConstant) :=
    fun _ hb _ _ hij _ => dyadic_upper (in_band hb) hij
  simpa only [show 2*(2:ℝ)-3 = 1 by norm_num,Real.rpow_one] using
    h.reverse_power hc hd (by norm_num) hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
