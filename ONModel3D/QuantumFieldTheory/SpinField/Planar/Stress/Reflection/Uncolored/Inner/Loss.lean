module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Variable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Arm

/-!
# Summing the inner recovery estimate

Good tables use the comparison with the uncut free cube. Each remaining
table costs at most its own probability under the punctured law. The
short interval of scale ratios is covered by total probability one.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

variable {a C : ℝ} {t s n : ℕ}

private theorem short (ht : 0 < t) (hs : 512*t ≤ s) (hl : s < 64*(64*t)) (a : ℝ) :
    1 ≤ (((1:ℝ) / 4096) ^ max a 0)⁻¹ * ((t : ℝ) / s) ^ a := by
  have ht' : (0 : ℝ) < t := by positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hm : (1 : ℝ) / 4096 ≤ (t : ℝ) / s := by
    rw [div_le_div_iff₀ (by norm_num) hs', one_mul, mul_comm]
    exact_mod_cast (show s ≤ 4096*t by omega)
  have h1 : (t : ℝ) / s ≤ 1 :=
    (div_le_one hs').mpr (by exact_mod_cast (show t ≤ s by omega))
  rw [le_inv_mul_iff₀ (by positivity), mul_one]
  exact (Real.rpow_le_rpow (by norm_num) hm (le_max_right _ _)).trans
    (Real.rpow_le_rpow_of_exponent_ge (by positivity) h1 (le_max_left _ _))

open Classical in
theorem BoundAll.outerWeight (h : BoundAll a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 512*t ≤ s → ∀ n : ℕ, 4*s ≤ n →
      (∑ ω : BondState (window (4*t) s) with Bad (64*t) s ω, weight (punctured t n) ω)
        ≤ C * ((t : ℝ) / s) ^ a := by
  obtain ⟨C, hC, hh⟩ := h
  refine ⟨max C (((1:ℝ) / 4096) ^ max a 0)⁻¹, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hh, eventually_gt_atTop 0] with t h ht s hs n hn
  rcases le_or_gt (64*(64*t)) s with hl | hl
  · exact (h (4*t) (by omega) le_rfl s hl n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun ω _ _ => weight_nonneg _ ω)).trans ?_
    rw [total]
    exact (short ht hs hl a).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

theorem BoundAll.innerLoss (h : BoundAll a) (hb : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ s : ℕ, 512*t ≤ s → ∀ n : ℕ, 4*s ≤ n →
      WallLoss (Report.freeLaw (box n)) (punctured t n) s C (C * ((t : ℝ) / s) ^ a) := by
  classical
  obtain ⟨D, hD, hd⟩ := innerUncoloredBound hb
  obtain ⟨C, hC, hc⟩ := h.outerWeight
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hc, eventually_gt_atTop 0] with t h ht s hs n hn F hm hx hv
  have hp (σ) : 0 ≤ F σ := by rcases hv σ with h | h <;> simp [h]
  have hu (σ) : F σ ≤ 1 := by rcases hv σ with h | h <;> simp [h]
  have hf : IsBoundedObservable F :=
    ⟨hm, 1, fun σ => (abs_of_nonneg (hp σ)).le.trans (hu σ)⟩
  have he (ω : BondState (window (4*t) s)) :
      (∫ σ, F σ * kernel ω σ ∂(punctured t n).toMeasure) ≤
        D * (∫ σ, F σ * kernel ω σ ∂(Report.freeLaw (box n)).toMeasure) +
          if Bad (64*t) s ω then weight (punctured t n) ω else 0 := by
    by_cases hw : Bad (64*t) s ω
    · rw [ite_eq_left hw]
      have hk := IsBoundedObservable.of_continuous (continuous_kernel ω)
      refine le_add_of_nonneg_of_le (mul_nonneg hD.le
        (integral_nonneg fun σ => mul_nonneg (hp σ) (kernel_nonneg ω σ))) ?_
      exact integral_mono ((hf.mul hk).integrable _) (hk.integrable _)
        fun σ => mul_le_of_le_one_left (kernel_nonneg ω σ) (hu σ)
    · rw [ite_eq_right hw, add_zero]
      exact hd t s n ht (by omega) (by omega) ω hw F hf hx hp
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω _ => he ω
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.mul_sum,
    sum_integral_kernel _ _ hf, sum_integral_kernel _ _ hf] at hsum
  exact hsum.trans (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (integral_nonneg hp))
    ((h s hs n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band
end
