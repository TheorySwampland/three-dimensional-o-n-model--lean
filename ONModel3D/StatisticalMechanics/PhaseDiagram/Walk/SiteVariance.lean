module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian

/-! The single-site variance test in ising-ii/random.md, lines 116–124. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open MeasureTheory Infrared

theorem variance_bound {N : ℕ+} {β C : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    (hβ : 0 < β) (he : IsErgodicGibbsState β μ) (hz : magnetization μ = 0)
    (hc : ∀ v : SpinSpace N, ‖v‖ = 1 → greenForm (Finsupp.single 0 v) ≤ C) :
    β ≤ N.val * C := by
  let f (i : Fin N) : Source N := Finsupp.single 0 (EuclideanSpace.single i 1)
  have hread (i : Fin N) (σ : SpinConfiguration N) : couple (f i) σ = (σ 0).val i := by
    simp [f, couple, pair, Finsupp.sum_single_index, EuclideanSpace.inner_single_left]
  have hunit (σ : SpinConfiguration N) : ∑ i, centered μ (f i) σ ^ 2 = 1 := by
    simp only [centered, hread, ← magnetization_apply, hz, PiLp.zero_apply, sub_zero]
    rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
  have hi (i : Fin N) : Integrable (fun σ => centered μ (f i) σ ^ 2) μ.toMeasure :=
    ((continuous_centered μ (f i)).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (i : Fin N) : (∫ σ, centered μ (f i) σ ^ 2 ∂μ.toMeasure) ≤ C / β :=
    (centered_second_moment he hβ (f i)).trans
      (div_le_div_of_nonneg_right (hc (EuclideanSpace.single i 1) (by simp)) hβ.le)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i
  rw [← integral_finsetSum _ (fun i _ => hi i), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at hs
  simpa [hunit] using (le_div_iff₀ hβ).mp hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
