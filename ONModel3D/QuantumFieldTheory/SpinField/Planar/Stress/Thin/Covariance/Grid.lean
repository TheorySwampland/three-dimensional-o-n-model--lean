module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.GridError
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Covariance.Weak

/-! # Covariance of two sampled tests

Both contact cells and cells on the diagonal are retained. Domination by
the inverse displacement is uniform over the changing pin sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance

open Critical Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase OrderedPhase.Rotation
open scoped Topology

variable {K : ℕ → Site → ℝ} {B : ℝ} {R : ℕ → Scale}

theorem row_error (hB : 0 ≤ B) (hK : ∀ n x, |K n x| ≤ B / (1 + dist x 0))
    (hR : Tendsto R atTop atTop) (f g : RealTest)
    (hf : HasCompactSupport (⇑f)) (hg : HasCompactSupport (⇑g)) :
    Tendsto (fun n => (∫ z, gridKernel (K n) (R n) z * gridAverage (R n) f g z) -
      (∫ z, gridKernel (K n) (R n) z * averaged f g z)) atTop (𝓝 0) := by
  obtain ⟨L,M,_,_,hu⟩ := exists_gridAverage_bound f g hf hg
  let J (z : Point 2) := B / ‖z‖
  have hJ : ∀ᵐ z ∂volume, ‖J z‖ ≤ B / ‖z‖ :=
    Eventually.of_forall fun z => (Real.norm_of_nonneg (div_nonneg hB (norm_nonneg z))).le
  have hJm : AEStronglyMeasurable J volume :=
    aestronglyMeasurable_const.div₀ continuous_norm.aestronglyMeasurable
  let S := Metric.closedBall (0 : Point 2) L
  have hj : Integrable (S.indicator J) := (integrable_indicator_iff
    Metric.isClosed_closedBall.measurableSet).mpr
      ((locallyIntegrable_displacement hJm hJ).integrableOn_isCompact (isCompact_closedBall _ _))
  have hi := (hj.mul_const M).add (integrable_displacement hJm hJ f g hf hg).norm
  have hi₁ (n : ℕ) := integrable_grid_pair (K n) (R n) f g hf hg
  have hi₂ (n : ℕ) := integrable_displacement (measurable_gridKernel (K n) (R n)).aestronglyMeasurable
    (grid_bound (hK n) (R n)) f g hf hg
  have hd : Tendsto (fun n => ∫ z, gridKernel (K n) (R n) z * gridAverage (R n) f g z -
      gridKernel (K n) (R n) z * averaged f g z) atTop (𝓝 (∫ _ : Point 2, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun n => ((hi₁ n).sub (hi₂ n)).aestronglyMeasurable) ?_ hi ?_
    · filter_upwards [eventually_fine hR] with n hn
      filter_upwards [grid_bound (hK n) (R n)] with z hz
      have hp : 0 ≤ J z := div_nonneg hB (norm_nonneg _)
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · change _ ≤ S.indicator J z * M
        by_cases hs : z ∈ S
        · rw [norm_mul,Set.indicator_of_mem hs]
          exact mul_le_mul hz (hu _ hn z).1 (norm_nonneg _) hp
        · have ht : L < ‖z‖ := by simpa [S,Metric.mem_closedBall] using hs
          rw [(hu _ hn z).2 ht,mul_zero,norm_zero,Set.indicator_of_notMem hs,zero_mul]
      · change _ ≤ ‖J z * averaged f g z‖
        rw [norm_mul,norm_mul,Real.norm_of_nonneg hp]
        exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    · filter_upwards [ae_all_iff.mpr fun n => grid_bound (hK n) (R n)] with z hz
      simp only [← mul_sub]
      apply isBoundedUnder_le_mul_tendsto_zero
      · exact isBoundedUnder_of_eventually_le (a := B / ‖z‖) (Eventually.of_forall hz)
      · simpa only [sub_self] using
          (tendsto_gridAverage hR f g hf hg z).sub_const (averaged f g z)
  simpa only [integral_sub (hi₁ _) (hi₂ _),integral_zero] using hd

/-- One subsequence works for all compact test pairs and for the chosen
sequence of grid covariance functions. -/
theorem row_pair (hB : 0 ≤ B) (hK : ∀ n x, |K n x| ≤ B / (1 + dist x 0))
    (hp : ∀ n x, 0 ≤ K n x) (hR : Tendsto R atTop atTop) :
    ∃ (k : ℕ → ℕ) (C : Point 2 → ℝ), StrictMono k ∧ LocallyIntegrable C volume ∧
      (∀ᵐ z ∂volume, 0 ≤ C z ∧ ‖C z‖ ≤ B / ‖z‖) ∧
      ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
        Tendsto (fun j => (R (k j)).val⁻¹ ^ 5 * ∑' z : Site, ∑' x : Site,
          f (samplePoint (R (k j)) x) *
          g (samplePoint (R (k j)) x + samplePoint (R (k j)) z) * K (k j) z)
          atTop (𝓝 (∫ p : Point 2 × Point 2, f p.1 * g p.2 * C (p.2 - p.1))) := by
  obtain ⟨k,C,hk,hm,hc,hw⟩ := row_limit K hK hp R
  have hb := hc.mono fun _ h => h.2
  refine ⟨k,C,hk,locallyIntegrable_displacement hm hb,hc,?_⟩
  intro f g hf hg
  have ht := hw _ (continuous_averaged f g hf hg) (compact_averaged f g hf hg)
  have hd := row_error (K := K ∘ k) hB (fun j => hK (k j)) (hR.comp hk.tendsto_atTop) f g hf hg
  simpa only [Function.comp_apply, sub_add_cancel, zero_add, integral_displacement hm hb f g hf hg,
    integral_grid_pair _ _ f g hf hg] using hd.add ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Covariance
end
