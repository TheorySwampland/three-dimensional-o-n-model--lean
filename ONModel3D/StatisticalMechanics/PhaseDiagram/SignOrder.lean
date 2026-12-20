module

public import ONModel3D.Definition
import Mathlib.Combinatorics.SetFamily.FourFunctions

/-! Finite four-functions comparison shared by the scalar model and
the signs of a projected vector spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Sign

theorem pair_rearrange (a b c d : ℝ) :
    a * b + c * d ≤ min a c * min b d + max a c * max b d := by
  rcases le_total a c with h | h <;> rcases le_total b d with k | k
  · simp [min_eq_left h, min_eq_left k, max_eq_right h, max_eq_right k]
  · rw [min_eq_left h, max_eq_right h, min_eq_right k, max_eq_left k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_left k, max_eq_right k]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr k)]
  · rw [min_eq_right h, max_eq_left h, min_eq_right k, max_eq_left k, add_comm]

theorem ordered_weighted_sums {A : Type*} [DistribLattice A] [OrderBot A] [Fintype A]
    {W P F : A → ℝ} (hw : ∀ σ, 0 < W σ) (hp : ∀ σ, 0 < P σ)
    (h : ∀ σ τ, W σ * P τ ≤ W (σ ⊓ τ) * P (σ ⊔ τ)) (hF : Monotone F) :
    (∑ σ, F σ * W σ) * (∑ σ, P σ) ≤ (∑ σ, F σ * P σ) * (∑ σ, W σ) := by
  let G (σ : A) := F σ - F ⊥
  have hg (σ) : 0 ≤ G σ := sub_nonneg.mpr (hF bot_le)
  have h := four_functions_theorem_univ (fun σ => G σ * W σ) P W (fun σ => G σ * P σ)
    (fun σ => mul_nonneg (hg σ) (hw σ).le) (fun σ => (hp σ).le) (fun σ => (hw σ).le)
    (fun σ => mul_nonneg (hg σ) (hp σ).le) (by
      intro σ τ
      rw [mul_assoc, mul_left_comm (W (σ ⊓ τ))]
      exact mul_le_mul (show G σ ≤ G (σ ⊔ τ) from sub_le_sub (hF le_sup_left) le_rfl)
        (h σ τ) (mul_pos (hw σ) (hp τ)).le (hg _))
  simp only [G, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  linear_combination h

theorem ordered_sums_of_equal_mass {A : Type*} [DistribLattice A] [OrderBot A] [Fintype A]
    {W P F : A → ℝ} (hw : ∀ σ, 0 < W σ) (hp : ∀ σ, 0 < P σ)
    (h : ∀ σ τ, W σ * P τ ≤ W (σ ⊓ τ) * P (σ ⊔ τ))
    (he : ∑ σ, W σ = ∑ σ, P σ) (hF : Monotone F) :
    ∑ σ, F σ * W σ ≤ ∑ σ, F σ * P σ := by
  have hz : 0 < ∑ σ, P σ := Finset.sum_pos (fun σ _ => hp _) Finset.univ_nonempty
  have hh := ordered_weighted_sums hw hp h hF
  rw [he] at hh
  exact le_of_mul_le_mul_right hh hz

end Sign

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
