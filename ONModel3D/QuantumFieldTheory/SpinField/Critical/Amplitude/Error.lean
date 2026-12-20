module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Boundary

/-! The two-colour error in the finite integral proof of (5) in
`continuity/resample.md`. Both magnetic errors are evaluated at the
same original inner amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D Λ : Finset Site} {β E E' : ℝ} {ρ c d : Site → ℝ} {u : ↥Λ → I}

private theorem two_errors {x x₀ y y₀ B : ℝ} (hb : 0 ≤ B)
    (hx : 0 ≤ x₀) (hy : 0 ≤ y) (hx' : x₀ ≤ B) (hy' : y ≤ B)
    (h₁ : |x-x₀| ≤ 2 * B * E) (h₂ : |y-y₀| ≤ 2 * B * E') :
    |x*y - x₀*y₀| ≤ 2 * B^2 * (E + E') := by
  rw [show x*y - x₀*y₀ = (x-x₀)*y + x₀*(y-y₀) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hy,abs_of_nonneg hx]
  have h := add_le_add (mul_le_mul h₁ hy' hy ((abs_nonneg _).trans h₁))
    (mul_le_mul hx' h₂ (abs_nonneg _) hb)
  exact h.trans_eq (by ring)

def errorFactor (β : ℝ) (D : Finset Site) : ℝ := 2 * (cost β D)^4

theorem compare_base (h : D ⊆ Λ) (hn : neighborhood D ⊆ Λ) (hb : 0 ≤ β)
    (hρ : 0 ≤ ρ) (hρ1 : ∀ x, ρ x ≤ 1) (hc : ∀ x, |c x| ≤ 1) (hd : ∀ x, |d x| ≤ 1)
    (hx : SignComparison β D Λ (profile ρ c u) (profile ρ 0 u) E)
    (hy : SignComparison β D Λ (profile ρ d (otherBlock u)) (profile ρ 0 (otherBlock u)) E')
    {F : (↥D → I) → ℝ} (hf : Continuous F) (hm : Monotone F)
    (hf0 : ∀ v, 0 ≤ F v) (hf1 : ∀ v, F v ≤ 1) :
    mean D (density β Λ ρ c d ∘ put h u) F ≤
      mean D (aligned β D ρ) F + errorFactor β D * (E + E') := by
  have hz (x : Site) : |(0 : Site → ℝ) x| ≤ 1 := by simp
  have hp := cost_pos β D
  have hl : mean D (density β Λ ρ 0 0 ∘ put h u) F ≤ mean D (aligned β D ρ) F := by
    simp only [Function.comp_def,density_put]
    exact mean_le_aligned h hb hρ
      (fun x _ => profile_bound hρ (c := 0) (fun x _ => by simpa using hρ x) u x)
      (profile_nonneg hρ le_rfl (otherBlock u)) hf hm
  have he : errorFactor β D * (E + E') = (cost β D)^2 * (2 * (cost β D)^2 * (E+E')) := by
    unfold errorFactor
    ring
  rw [he]
  refine le_trans ?_ (add_le_add hl le_rfl)
  refine mean_le_of_ratio ((continuous_density _ _ _ _ _).comp (continuous_put h u))
    (fun _ => density_pos _ _ _ _ _ _) ((continuous_density _ _ _ _ _).comp (continuous_put h u))
    (fun _ => density_pos _ _ _ _ _ _) hf hf0 hf1 (read h u) (pow_pos hp 2) ?_ ?_
  · intro v
    simp only [Function.comp_apply,put_read,density_ratio_put,sq,mul_inv_rev]
    exact mul_le_mul (change_bounds h β hρ hρ1 hc u v).1
      (change_bounds h β hρ hρ1 hd (otherBlock u) (otherBlock v)).1
      (inv_nonneg.mpr hp.le) (change_pos _ _ _ _ _ _).le
  · intro v
    simp only [Function.comp_apply,put_read,density_ratio_put]
    exact two_errors hp.le (change_pos _ _ _ _ _ _).le (change_pos _ _ _ _ _ _).le
      (change_bounds h β hρ hρ1 hz u v).2
      (change_bounds h β hρ hρ1 hd (otherBlock u) (otherBlock v)).2
      (change_close h hn hρ hρ1 hc hx v) (change_close h hn hρ hρ1 hd hy (otherBlock v))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
