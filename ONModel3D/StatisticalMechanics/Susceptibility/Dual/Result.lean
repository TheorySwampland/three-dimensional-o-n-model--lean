module

public import ONModel3D.StatisticalMechanics.Susceptibility.Dual.Series

/-! Uniform scalar conclusions of neutrality/tile.md (5), including the
two partial sums and the logarithmic powers at a common small radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual

theorem uniform {B A C : ℝ} (hB : 0 < B) (hA : 0 < A) (hC : 0 < C) :
    ∃ c D r K : ℝ, 0 < c ∧ 0 < D ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < K ∧
      ∀ g : ℝ → ℝ, Pressure.Shape B g → Pressure.Linear g 1 A → Pressure.Tile g C →
      (∀ b : ℝ, ∃ D : ℝ, Pressure.Linear g b D) →
      DyadicBound g (Pressure.dual g) K ∧
      (∀ μ : ℝ, |μ| ∈ Set.Ioo (0 : ℝ) r →
        c * |μ| ^ 3 / Real.log (1 / |μ|) ^ 2 ≤ g μ) ∧
      (∀ v : ℝ, |v| ∈ Set.Ioo (0 : ℝ) r →
        Pressure.dual g v ≤ D * |v| ^ (3 / 2 : ℝ) * Real.log (1 / |v|)) := by
  obtain ⟨K, hK, hd⟩ := dyadic hB hA hC
  have hr := cutoff_gt hC
  refine ⟨coefficient C, 128 * C, (cutoff C)⁻¹, K, coefficient_pos hC, by positivity,
    ⟨inv_pos.mpr (zero_lt_one.trans hr), inv_lt_one_of_one_lt₀ hr⟩, hK, ?_⟩
  intro g hg hl ht hs
  exact ⟨hd g hg hl ht hs, fun _ hμ => gain hC ht hμ, fun _ hv => energy hC ht hv⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Dual
