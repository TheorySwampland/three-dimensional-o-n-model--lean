module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Bias

/-! Uniform pendant prediction estimates from the weighted information
inequality for the lattice signals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology

theorem of_estimate_bound {N : ℕ+} {β : ℝ} {a b c : Fin N}
    (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    {C : ℝ} (hC : 0 < C) (hI : Estimate hab β C) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ {R : ℕ} (P : Plan (DyadicTorus k) R), P.Valid → ∀ j v, u ^ 10 ≤ v → v ≤ 1 →
        intensity hab (dyadicAction β a b k s h) P j ≤ v →
        Bounds hab (dyadicAction β a b k s h) P j c (level β a b k s h) u v := by
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), u < 1 / 8 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, hsmall, eventually_bias hβ hab hca hcb,
    factor_eventually N C] with u h0 hu hg hF
  change 0 < u at h0
  filter_upwards [hg, Record.eventually_ripple N (B := 1) (pow_pos h0 375)
    (pow_pos h0 10)] with k hg hr s h p R P hP j v hv hv1 hi
  have hv0 := (pow_pos h0 10).trans_le hv
  have hr' := (one_mul _).symm.trans_le (hr h p.field)
  have hs := shift_le p hu.le hv
  have he := of_estimate hI p hv0 hv1 (hr'.trans hv) hs hP hi
  have hB : 0 ≤ C * (1 + Real.log v ^ 2) * Real.sqrt v := by positivity
  obtain ⟨h1, h2, h3⟩ := costs_le hC.le h0 p.small hv hv1 hs hF
  refine ⟨fun w hw hw' => ?_, fun w hw hw' => ?_, ?_⟩
  · exact (he.first hB p hP hw hw').trans (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
  · exact (he.second hB hβ hca hcb p hP (hg s h p) hw hw').trans
      (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  · exact (he.mean hB hβ hca hcb p hP (hg s h p) hi).trans h3

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
