module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Contradiction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Mass.Integral

/-! The contradiction with the original, unnormalized bridge integrals.
The first-crossing endpoints and both kinds of retention concern the same
mass function, even when the first selected interval is far inside R. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget

open Filter
open scoped Topology ENNReal

/-- Combine the raw endpoint estimates in growth/height.md (4), the
short loss in returnmark/step.md (2) and the long retention in
growth/long.md (1). All scale choices precede the finite mass experiment. -/
theorem contradiction_of_ennreal {X : ℕ → ℝ} {C c D : ℝ}
    (hX : ∀ n, 0 < X n) (hg : Growth (dyadicLog X) C)
    (houter : ∃ᶠ N : ℕ in atTop, IsRecord (dyadicLog X) (5/6) N ∧ dyadicLog X N ≤ 7/4 * N)
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (hm : ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ (δ : ℝ) (J : ℕ), ∀ᶠ k : ℕ in atTop,
        ∃ (I V : ℕ) (A B : ℝ), 0 < A ∧ 0 < B ∧
          ∀ᶠ N : ℕ in atTop, IsRecord (dyadicLog X) (5/6) N →
            ∀ L, Admissible (dyadicLog X) η k₀ k J N L →
              ∃ (M : ℕ → ℝ≥0∞) (U : ℝ),
                (∀ i < L.length, M (i + 1) ≤ M i) ∧ 0 < U ∧
                M 0 ≤ ENNReal.ofReal (A * X (2 ^ N)) ∧
                ENNReal.ofReal ((2 : ℝ) ^ N / U) ≤ ENNReal.ofReal B * M L.length ∧
                U ≤ Real.exp (D * δ * longCount L + D / (k₀ : ℝ) ^ 2 * shortCount L) ∧
                (∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = false →
                  M (i + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-c)) * M i) ∧
                (∀ (i : ℕ) (hi : i < L.length), I ≤ i → V ≤ L[i].v → L[i].long = true →
                  M (i + 1) ≤ ENNReal.ofReal ((2 : ℝ) ^ (τ * k) *
                    Real.sqrt (X (2 ^ L[i].u) / X (2 ^ L[i].v))) * M i)) : False := by
  apply contradiction (D := D / Real.log 2) hg houter hc hc₁
  filter_upwards [hm] with k₀ h₀
  filter_upwards [h₀] with η hη
  filter_upwards [hη] with τ hτ
  obtain ⟨δ, J, hj⟩ := hτ
  refine ⟨J, D / Real.log 2 * δ, ?_⟩
  filter_upwards [hj] with k hk
  obtain ⟨I, V, A, B, hA, hB, hn⟩ := hk
  refine ⟨I, V, 0, Real.logb 2 A + Real.logb 2 B, ?_⟩
  filter_upwards [hn] with N hN
  intro hr L hL
  obtain ⟨M, U, hdec, hU, hin, hout, hwave, hshort, hlong⟩ := hN hr L hL
  obtain ⟨hb, hu⟩ := mass_bounds_of_ennreal hX hL hdec hA hB hU hin hout hwave hshort hlong
  exact ⟨_, hb.trim 0, hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget
end
