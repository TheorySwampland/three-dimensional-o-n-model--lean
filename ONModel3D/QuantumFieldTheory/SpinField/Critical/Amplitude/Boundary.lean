module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Variation

/-! The comparison of true and free signs only uses local tests in
the fixed neighborhood, at the original amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Sign (Assignment)

variable {D Λ : Finset Site} {β E : ℝ} {ρ c : Site → ℝ}

def SignComparison (β : ℝ) (D Λ : Finset Site) (z z₀ : Site → ℝ) (E : ℝ) : Prop :=
  ∀ f : Assignment Λ → ℝ, DependsOn f (Subtype.val ⁻¹' (neighborhood D : Set Site)) →
    (∀ b, |f b| ≤ cost β D) →
    |(∑ b, f b * prob β z b) - ∑ b, f b * prob β z₀ b| ≤ 2 * cost β D * E

theorem abs_profile_le (hρ : 0 ≤ ρ) (hρ1 : ∀ x, ρ x ≤ 1)
    (hc : ∀ x, |c x| ≤ 1) (u : ↥Λ → I) (x : Site) : |profile ρ c u x| ≤ 1 := by
  by_cases hx : x ∈ Λ
  · rw [profile_in _ _ _ hx,abs_of_nonneg (mul_nonneg (hρ _) (radius_nonneg _ _))]
    exact (mul_le_of_le_one_right (hρ _) (Real.sqrt_le_one.mpr
      (unitInterval.le_one _))).trans (hρ1 _)
  · rw [profile_out _ _ _ hx]
    exact hc _

theorem profile_put_out (h : D ⊆ Λ) (ρ c : Site → ℝ) (u : ↥Λ → I) (v : ↥D → I)
    (x : Site) (hx : x ∉ D) : profile ρ c u x = profile ρ c (put h u v) x := by
  rw [profile_put,profile_out _ _ _ hx]

theorem profile_in_neighborhood (h : neighborhood D ⊆ Λ)
    (ρ c : Site → ℝ) (u : ↥Λ → I) (x : Site) (hx : x ∈ neighborhood D) :
    profile ρ c u x = profile ρ 0 u x := by
  rw [profile_in _ _ _ (h hx),profile_in _ _ _ (h hx)]

def change (h : D ⊆ Λ) (β : ℝ) (ρ c : Site → ℝ) (u : ↥Λ → I) (v : ↥D → I) : ℝ :=
  mass β Λ (profile ρ c (put h u v)) / mass β Λ (profile ρ c u)

theorem change_bounds (h : D ⊆ Λ) (β : ℝ) (hρ : 0 ≤ ρ) (hρ1 : ∀ x, ρ x ≤ 1)
    (hc : ∀ x, |c x| ≤ 1) (u : ↥Λ → I) (v : ↥D → I) :
    (cost β D)⁻¹ ≤ change h β ρ c u v ∧ change h β ρ c u v ≤ cost β D :=
  ratio_bounds h β (profile_put_out h ρ c u v) (abs_profile_le hρ hρ1 hc u)
    (abs_profile_le hρ hρ1 hc _)

theorem change_close (h : D ⊆ Λ) (hn : neighborhood D ⊆ Λ)
    (hρ : 0 ≤ ρ) (hρ1 : ∀ x, ρ x ≤ 1) (hc : ∀ x, |c x| ≤ 1) {u : ↥Λ → I}
    (hs : SignComparison β D Λ (profile ρ c u) (profile ρ 0 u) E) (v : ↥D → I) :
    |change h β ρ c u v - change h β ρ 0 u v| ≤ 2 * cost β D * E := by
  have he (b : Assignment Λ) := reweight_congr β b
    (profile_in_neighborhood hn ρ c u) (profile_in_neighborhood hn ρ c (put h u v))
  rw [change,change,ratio_eq h β (profile_put_out h ρ c u v),
    ratio_eq h β (profile_put_out h ρ 0 u v)]
  simp only [← he]
  refine hs _ (reweight_local _ _ _ _ _) fun b => ?_
  rw [reweight,abs_of_pos (Real.exp_pos _)]
  exact (reweight_bounds β D b (abs_profile_le hρ hρ1 hc u)
    (abs_profile_le hρ hρ1 hc _)).2

theorem change_pos (h : D ⊆ Λ) (β : ℝ) (ρ c : Site → ℝ) (u : ↥Λ → I) (v : ↥D → I) :
    0 < change h β ρ c u v := div_pos (mass_pos _ _ _) (mass_pos _ _ _)

theorem density_ratio_put (h : D ⊆ Λ) (β : ℝ) (ρ c d : Site → ℝ)
    (u : ↥Λ → I) (v : ↥D → I) :
    density β Λ ρ c d (put h u v) / density β Λ ρ c d u =
      change h β ρ c u v * change h β ρ d (otherBlock u) (otherBlock v) := by
  rw [density,density,put_otherBlock,change,change,div_mul_div_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
