module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost.Edge
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Path.Basic
import Mathlib.Tactic

/-! On a path reaching the wall, both endpoints are incident to open edges.
In the absence of a weak open edge, their product pays for the connection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost

open Finset ShortArm.Flag Classical

variable {A B : Finset Bond} {t : Site → ℝ} {d : ℝ} {x y : Site} {S : Finset Site}

theorem lower (hAB : A ⊆ B) (hne : x ≠ y) (hxy : conn A x y)
    (hc : ∀ e ∈ weak B t d, e ∉ A) : d ≤ |t x| := by
  obtain ⟨e,he,hs⟩ := conn_first hne hxy
  by_contra! hx
  refine hc e (mem_filter.mpr ⟨hAB he, ?_⟩) he
  rcases hs with he' | he'
  · exact Or.inl (he'.symm ▸ hx)
  · exact Or.inr (he'.symm ▸ hx)

theorem arm_le (hd : 0 < d) (hx : x ∉ S) (hAB : A ⊆ B) (t : Site → ℝ) :
    arm x S A ≤ (∑ e ∈ weak B t d, if e ∈ A then (1:ℝ) else 0) +
      (d^2)⁻¹ * ∑ y ∈ S, |t x| * |t y| * (if conn A x y then 1 else 0) := by
  have h₁ (e : Bond) (_ : e ∈ weak B t d) : 0 ≤ (if e ∈ A then (1:ℝ) else 0) := by
    split <;> norm_num
  have h₂ (y : Site) (_ : y ∈ S) :
      0 ≤ |t x| * |t y| * (if conn A x y then (1:ℝ) else 0) := by
    split <;> positivity
  have h₃ := mul_nonneg (inv_nonneg.mpr (sq_nonneg d)) (sum_nonneg h₂)
  unfold arm
  split
  · rename_i hh
    by_cases hc : ∀ e ∈ weak B t d, e ∉ A
    · obtain ⟨y,hy,hxy⟩ := hh
      have hne : x ≠ y := fun he => hx (he.symm ▸ hy)
      have ha := lower hAB hne hxy hc
      have hb := lower hAB hne.symm (conn_symm hxy) hc
      refine le_add_of_nonneg_of_le (sum_nonneg h₁) ?_
      rw [le_inv_mul_iff₀ (sq_pos_of_pos hd), mul_one]
      refine le_trans ?_ (single_le_sum h₂ hy)
      rw [ite_eq_left hxy, mul_one, sq]
      exact mul_le_mul ha hb hd.le (abs_nonneg _)
    · push Not at hc
      obtain ⟨e,he,heA⟩ := hc
      refine le_add_of_le_of_nonneg (le_trans ?_ (single_le_sum h₁ he)) h₃
      rw [ite_eq_left heA]
  · exact add_nonneg (sum_nonneg h₁) h₃

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost
end
