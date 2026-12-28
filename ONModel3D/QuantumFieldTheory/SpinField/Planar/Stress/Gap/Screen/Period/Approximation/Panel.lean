module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Approximation.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near.Ratio

/-! # From separated time layers to two periodic blocks -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology
open StatisticalMechanics Construction

namespace Approximation.Layer

open StatisticalMechanics.LayerBridge

variable {R L s : ℕ} {a b : Site → ℝ} {u v : Site} {C D : ℝ}

theorem layer_sum (hR : 0 < R) (hD : 0 ≤ D) (F : ℤ → ℤ → ℝ)
    (hF : ∀ t ∈ times R, ∀ t' ∈ times R, |F t t'| ≤ D / 81) :
    |(∑ t ∈ times R, ∑ t' ∈ times R, F t t') / (R:ℝ)^2| ≤ D := by
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hR
  rw [abs_div,abs_of_nonneg (sq_nonneg (R:ℝ)), div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ times R, ∑ _t' ∈ times R, D / 81 := by
      refine Finset.sum_le_sum fun t ht => ?_
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hF t ht))
    _ = ((times R).card:ℝ)^2 * (D / 81) := by
      rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ ≤ (9 * (R:ℝ))^2 * (D / 81) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (card_times hR) 2) (by positivity)
    _ = _ := by ring

theorem entry_bound [NeZero L] (hL : 16*R ≤ L) (hD : 0 ≤ D)
    (huv : 128*(s:ℤ) ≤ v 0 - u 0)
    (hu : ∀ x, x-u ∉ box s → a x = 0) (hv : ∀ x, x-v ∉ box s → b x = 0)
    {t t' : ℤ} (ht : t ∈ times R) (ht' : t' ∈ times R)
    (hK : ∀ d : ℕ, 2*s ≤ d → d ≤ L →
      |K (Grid.u L) (Grid.v L) betaChi (d:Time L) (slice L a t) (slice L b t')| ≤ D) :
    |entry L a b t t'| ≤ D := by
  by_cases hi : -(s:ℤ) ≤ t-u 0 ∧ t-u 0 ≤ s
  · by_cases hj : -(s:ℤ) ≤ t'-v 0 ∧ t'-v 0 ≤ s
    · rw [times, Finset.mem_Icc] at ht ht'
      have hd : 0 ≤ t' - t := by omega
      have cast : ((t'-t).toNat : Time L) = (t' : Time L) - t := by
        rw [← Int.cast_sub, ← Int.cast_natCast, Int.toNat_of_nonneg hd]
      have he := hK (t'-t).toNat (by omega) (by omega)
      rw [cast, ← K_translate, abs_neg] at he
      exact he
    simpa only [entry, Twist.average, row_zero hv hj, mul_zero, zero_mul, integral_zero,
      zero_div, abs_zero] using hD
  simpa only [entry, Twist.average, row_zero hu hi, zero_mul, integral_zero,
    zero_div, abs_zero] using hD

end Approximation.Layer

open Approximation.Layer

/-- There are at most `9*R` time layers per block. The two factors `1/R` in
the blocks remove the size dependence from the sum of the layer estimates. -/
theorem Near.Transverse.periodicSmall {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (h : Near.Transverse ν) : PeriodicSmall ν := by
  intro k n C ε hc he
  obtain ⟨A₀,hK⟩ := h k n hc (show 0 < ε / 81 by positivity)
  refine ⟨2*k+1, A₀, ?_⟩
  intro R hR L _ hL hn A hA hrec s hk hs u v _ _ huv a b ha hb hu hv
  have hr : 0 < R := by omega
  have hs' : 3 ≤ s := by
    by_contra! ht
    have hle := hk.trans (Nat.mul_le_mul_left k (by omega : s ≤ 2))
    omega
  rw [Approximation.Layer.average hr hL ha hb]
  refine layer_sum hr (by positivity) _ fun t ht t' ht' =>
    entry_bound hL (by positivity) huv hu hv ht ht' ?_
  intro d hd hd'
  exact (hK R s hs' hk hs L hL hn A hA hrec _ _
    (slice_bound ha t) (slice_bound hb t') (slice_zero ha t) (slice_zero hb t')
    d hd hd').trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
