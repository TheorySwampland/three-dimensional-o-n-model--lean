module

public import ONModel3D.StatisticalMechanics.Susceptibility.Tile.Cost

/-! From the finite chessboard inequality and the field comparison to the
dyadic lower bound on the bulk gain in tile (4)–(5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile

open Filter
open PhaseDiagram (DyadicTorus)
open scoped Topology

theorem of_cube {C : ℝ} (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (g : ℝ → ℝ) (f : ℝ → ℝ → ℕ → ℝ),
      (∀ h : ℝ, 0 < h → ∀ t : ℝ, ∃ p : ℝ, Tendsto (f h t) atTop (𝓝 p) ∧ p ≤ g t + h) →
      (∀ r : ℕ, ∀ h : ℝ, 0 < h → ∀ t : ℝ, ∀ᶠ k : ℕ in atTop, r ≤ k ∧
        (h^2/4 * Real.exp (|t| * (2:ℝ)^r) * (1 / (C * ((2:ℝ)^r)^8))) ^ ((2^(k-r):ℕ)^3) *
          Real.exp (-(2*h*Fintype.card (DyadicTorus k))) ≤
            Real.exp ((Fintype.card (DyadicTorus k) : ℝ) * f h t k)) → Pressure.Tile g D := by
  refine ⟨cost C, cost_pos C, ?_⟩
  intro g f hf hb t r
  let h := ((4 * (2:ℝ)^r)^3)⁻¹
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨p, hp, hpg⟩ := hf h hh t
  refine unit_field hC (one_le_pow₀ one_le_two) ?_
  exact log_weight_limit (by positivity) hp hpg (hb r h hh t)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Tile
