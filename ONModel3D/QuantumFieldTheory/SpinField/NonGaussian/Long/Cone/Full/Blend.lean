module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Smear

/-! Sum a profile around the moved centres against a slowly varying weight. If the grid sum of the profile is close to a constant, the result is this constant times the integral of the weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State State.Arrival
open Height.Wave (Space)
open scoped Topology
variable {k : Measure Space} {H g : Space → ℝ} {c δ μ τ s : ℝ} {T : Finset Site} {p : Site → Space}

theorem blend [IsFiniteMeasure k] (hH : Window H 1) (hg : Window g 6) (hg' : ∀ x, g x ≤ 1)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (hs : ∀ x : Space, ‖x‖ ≤ 7 → |∑ n ∈ T, H (x-p n) - c| ≤ δ)
    (hm : ∀ x y, H (x-y) ≠ 0 → |g y - g x| ≤ μ) :
    |∑ n ∈ T, g (p n) * at_centre k (p n) H - c * ∫ x, g x ∂k| ≤ (μ*(c+δ)+δ) * k.real Set.univ := by
  have hi (n : Site) : Integrable (fun x => g (p n) * H (x-p n)) k :=
    ((hH.moved (p := p n) le_rfl le_rfl).integrable_measure k).const_mul _
  have he : ∑ n ∈ T, g (p n) * at_centre k (p n) H - c * ∫ x, g x ∂k =
      ∫ x, (∑ n ∈ T, g (p n) * H (x-p n) - c * g x) ∂k := by
    rw [integral_sub (integrable_finsetSum _ fun n _ => hi n) ((hg.integrable_measure k).const_mul c),
      integral_finsetSum _ fun n _ => hi n,integral_const_mul]
    simp only [at_centre,integral_const_mul]
  rw [he,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  by_cases hx : ‖x‖ ≤ 7
  · have h₁ := abs_le.mp (hs x hx)
    have h₂ : |∑ n ∈ T, (g (p n) - g x) * H (x-p n)| ≤ μ * (c+δ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => ?_ :
        _ ≤ ∑ n ∈ T, μ * H (x-p n)).trans ?_)
      · rw [abs_mul,abs_of_nonneg (hH.nonneg _)]
        by_cases h0 : H (x-p n) = 0
        · rw [h0,mul_zero,mul_zero]
        · exact mul_le_mul_of_nonneg_right (hm x (p n) h0) (hH.nonneg _)
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (by linarith [h₁.2]) hμ
    have h₃ : ∑ n ∈ T, g (p n) * H (x-p n) - c * g x =
        ∑ n ∈ T, (g (p n) - g x) * H (x-p n) + g x * (∑ n ∈ T, H (x-p n) - c) := by
      simp only [sub_mul]
      rw [Finset.sum_sub_distrib,← Finset.mul_sum]
      ring
    rw [h₃]
    refine (abs_add_le _ _).trans (add_le_add h₂ ?_)
    rw [abs_mul,abs_of_nonneg (hg.nonneg x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg' x)).trans (hs x hx)
  · have h0 : g x = 0 := hg.outside x (by linarith)
    rw [h0,mul_zero,sub_zero,Finset.sum_eq_zero fun n _ => ?_,abs_zero]
    · exact add_nonneg (mul_nonneg hμ (add_nonneg hc hδ)) hδ
    by_cases hh : ‖x-p n‖ ≤ 1
    · have := norm_sub_norm_le x (p n)
      rw [hg.outside (p n) (by linarith),zero_mul]
    · rw [hH.outside _ (not_le.mp hh),mul_zero]

/-- The cells themselves. -/
theorem blend_cell [IsFiniteMeasure k] (hg : Window g 6) (hg' : ∀ x, g x ≤ 1) (hμ : 0 < μ) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ, (10:ℝ) ≤ N*τ →
      |∑ n ∈ box N, g (grid τ n) * at_centre k (grid τ n) (cell τ) - ∫ x, g x ∂k| ≤ μ * k.real Set.univ := by
  obtain ⟨β,hβ,hb⟩ := Metric.uniformContinuous_iff.mp hg.uniform μ hμ
  filter_upwards [Ioo_mem_nhdsGT (show 0 < min (1/2) (β/2) by positivity)] with τ hτ N hN
  have h₁ := hτ.2.trans_le (min_le_left ..)
  have h₂ := hτ.2.trans_le (min_le_right (1/2) (β/2))
  have hw := cell_window hτ.1
  have h := blend (k := k) (H := cell τ) (c := 1) (δ := 0) (μ := μ) (T := box N) (p := grid τ)
    (hw.widen (by linarith)) hg hg' zero_le_one le_rfl hμ.le (fun x hx => ?_) fun x y hh => ?_
  · simpa only [one_mul,add_zero,mul_one] using h
  · have hs := cell_sum (N := N) (x := x) hτ.1 (by linarith)
    exact (abs_eq_zero.mpr (sub_eq_zero.mpr hs)).le
  · have hn : ‖x-y‖ ≤ 2*τ := by
      by_contra! hn
      exact hh (hw.outside _ hn)
    refine (hb (a := y) (b := x) ?_).le
    rw [dist_comm,dist_eq_norm]
    linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
