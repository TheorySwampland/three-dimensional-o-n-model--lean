module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Fee.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Wedge.Envelope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Angular cutoffs leave an annulus and a sector. The first uses
a pointwise half-disk bound, and the second integrates the reciprocal
radius between its two positive endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Variation.Wedge
open scoped Interval

variable {S : Finset Sweep.Site → ℝ} {M K A b : ℝ}

theorem annulus (hs : StripEntropy S M) (he : ExteriorDecay S) (hk : 0 ≤ K)
    (hh : Step.HalfBound S K) (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100)) :
    (∫ l in Ioo (A*√b) (2*A), l * Erase.B S (l/2)) ≤ 32 * budget S A / √b := by
  have hp := sqrt_pos.mpr hb.1
  have hq : √b ≤ 1 := sqrt_le_one.mpr (by linarith only [hb.2])
  have hx := mul_pos hA hp
  have hw := budget_nonneg hs he hk hh A
  let D := 16 * budget S A / (A*√b)
  have hd : 0 ≤ D := by unfold D; positivity
  have hi : IntegrableOn (fun _ : ℝ => D) (Ioo (A*√b) (2*A)) :=
    integrableOn_const measure_Ioo_lt_top.ne
  refine le_trans (b := ∫ _ in Ioo (A*√b) (2*A), D) ?_ ?_
  · refine integral_mono_of_nonneg ?_ hi ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
      exact mul_nonneg (hx.trans hl.1).le (Erase.B_nonneg hs he _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with l hl
    have hl' := hx.trans hl.1
    have hy : l/2 ≤ A := by linarith only [hl.2]
    have h₁ := budget_half hs he hk hh (half_pos hl')
    have h₂ := budget_mono hs he hk hh (half_pos hl') hA hy
    refine (le_div_iff₀ hx).mpr ?_
    refine (mul_le_mul_of_nonneg_left hl.1.le
      (mul_nonneg hl'.le (Erase.B_nonneg hs he (l/2)))).trans ?_
    linarith only [h₁,h₂]
  rw [setIntegral_const,volume_real_Ioo,smul_eq_mul,
    max_eq_left (by linarith only [hA,mul_le_of_le_one_right hA.le hq] : 0 ≤ 2*A-A*√b)]
  refine (mul_le_mul_of_nonneg_right (sub_le_self _ hx.le) hd).trans_eq ?_
  unfold D
  field_simp
  ring

theorem sector (hA : 0 < A) (hb : b ∈ Ioc (0:ℝ) (1/100)) {D : ℝ} (hd : 0 ≤ D) :
    IntegrableOn (fun r => D * r⁻¹) (Ioo (b*A) (4*A)) ∧
      (∫ r in Ioo (b*A) (4*A), D * r⁻¹) ≤ 4 * D / √b := by
  have hp := mul_pos hb.1 hA
  have hu : b*A ≤ 4*A := mul_le_mul_of_nonneg_right (by linarith only [hb.2]) hA.le
  have hz : (0:ℝ) ∉ [[b*A,4*A]] := by
    rw [uIcc_of_le hu]
    exact fun h => hp.not_ge h.1
  have hi : ContinuousOn (fun r : ℝ => r⁻¹) [[b*A,4*A]] :=
    continuousOn_id.inv₀ (fun _ h => fun he => hz (he ▸ h))
  have hw : IntegrableOn (fun r : ℝ => r⁻¹) (Ioo (b*A) (4*A)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mp (hi.intervalIntegrable ..)
  refine ⟨hw.const_mul D,?_⟩
  have hq := sqrt_pos.mpr hb.1
  have he : 4*A/(b*A) = (2/√b)^2 := by
    rw [div_pow,sq_sqrt hb.1.le]
    field_simp
    ring
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hu,
    integral_inv hz,he,log_pow, Nat.cast_ofNat]
  have hl := log_le_sub_one_of_pos (show 0 < 2/√b by positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hl.trans (sub_le_self _ zero_le_one)) (by norm_num : (0:ℝ) ≤ 2)) hd).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Fee
end
