module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Approximation

/-! # Removing the low angular modes before averaging -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory

variable {f : ℝ → ℂ} {a : ℤ → ℂ} {m : ℕ} {N D A ε δ η : ℝ}

theorem series_continuous (N : ℝ) (a : ℤ → ℂ) : Continuous (series N a) :=
  continuous_finsetSum _ fun k _ => continuous_const.mul (wave_continuous k)

theorem coeff_series (N : ℝ) (a : ℤ → ℂ) (k : ℤ) :
    coeff (series N a) k = if k ∈ band N then a k else 0 := by
  have hi (j) : Integrable (fun t => a j * wave j t * wave (-k) t) angles :=
    integrable_angles ((continuous_const.mul (wave_continuous _)).mul (wave_continuous _))
  simp only [coeff, series, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp_rw [mul_assoc, integral_const_mul]
  change (∑ j ∈ band N, a j * coeff (wave j) k) = _
  simp [coeff_wave]

private theorem power_difference {z : ℂ} (hz : ‖z‖ = 1) (m : ℕ) :
    ‖z^m - 1‖ ≤ (m : ℝ) * ‖z-1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simp [norm_pow, hz]

private theorem wave_chord (k : ℤ) (x : ℝ) :
    ‖wave k x - 1‖ ≤ |(k : ℝ)| * ‖wave 1 x - 1‖ := by
  obtain ⟨m, hm⟩ := k.eq_nat_or_neg
  rcases hm with h | h
  · rw [h, wave_pow, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact power_difference (wave_norm _ _) _
  rw [h, wave_neg, wave_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
    abs_of_nonneg (Nat.cast_nonneg _)]
  simpa using (show ‖starRingEnd ℂ (wave 1 x ^ m - 1)‖ ≤ (m : ℝ) * ‖wave 1 x - 1‖ by
    rw [Complex.norm_conj]
    exact power_difference (wave_norm _ _) _)

theorem wave_difference (k : ℤ) (t x : ℝ) :
    ‖wave k t - wave k x‖ ≤ |(k : ℝ)| * ‖wave 1 (t-x) - 1‖ := by
  have he : wave k (t-x) * wave k x = wave k t := by
    rw [wave_translate, mul_assoc, ← wave_add, neg_add_cancel, wave_zero, mul_one]
  have hs := wave_chord k (t-x)
  rwa [← mul_one ‖wave k (t-x) - 1‖, ← wave_norm k x, ← norm_mul, sub_mul,
    he, one_mul] at hs

theorem band_le {k : ℤ} (hk : k ∈ band N) : |(k : ℝ)| ≤ N^2 := by
  have hi : |k| ≤ ⌊N^2⌋ := abs_le.mpr (Finset.mem_Icc.mp hk)
  exact le_trans (by exact_mod_cast hi) (Int.floor_le _)

theorem series_difference (ha : ∀ k ∈ band N, ‖a k‖ ≤ A) (t x : ℝ) :
    ‖series N a t - series N a x‖ ≤
      (band N).card * (A * N^2) * ‖wave 1 (t-x)-1‖ := by
  have hA := (norm_nonneg _).trans (ha 0 (zero_mem _))
  rw [series, series, ← Finset.sum_sub_distrib, mul_assoc ((band N).card : ℝ),
    ← nsmul_eq_mul, ← Finset.sum_const]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [← mul_sub, norm_mul, mul_assoc]
  exact mul_le_mul (ha k hk) ((wave_difference _ _ _).trans
    (mul_le_mul_of_nonneg_right (band_le hk) (norm_nonneg _))) (norm_nonneg _) hA

theorem Variation.residual (hv : Variation f D ε) (ha : ∀ k ∈ band N, ‖a k‖ ≤ A) :
    Variation (f - series N a) (D + (band N).card * (A*N^2)) ε := by
  intro x t
  rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (hv x t) (series_difference ha t x)).trans_eq
    (by ring))

theorem approximation (hf : Integrable f angles) (hv : Variation f D ε)
    (hD : 0 ≤ D) (hδ : 0 < δ) (hm : 0 < m)
    (ha : ∀ k ∈ band N, ‖a k‖ ≤ A)
    (hc : ∀ k : ℤ, |k| ≤ (m : ℤ) →
      ‖coeff f k - if k ∈ band N then a k else 0‖ ≤ η) (x : ℝ) :
    let L := D + (band N).card * (A*N^2)
    ‖f x - series N a x‖ ≤ L*δ + ε + L*(4/δ)/m + m*η := by
  have hA := (norm_nonneg _).trans (ha 0 (zero_mem _))
  have hg := integrable_angles (series_continuous N a)
  exact (hv.residual ha).bound (hf.sub hg) (by positivity) hδ hm x
    fun k hk => by rw [coeff_sub hf hg, coeff_series]; exact hc k hk

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
