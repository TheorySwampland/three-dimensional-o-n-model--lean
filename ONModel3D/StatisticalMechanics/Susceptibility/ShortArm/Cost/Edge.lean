module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Definition
import Mathlib.Tactic

/-! An edge incident to a site of small amplitude has small opening
probability for every fixed spin configuration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost

open Finset ShortArm.Flag
open ExternalField.Decay (target)

variable {N : ℕ+} {β d : ℝ} {Λ : Finset Site}
    {B : Finset Bond} {t : Site → ℝ} {e : Bond}

def weak (B : Finset Bond) (t : Site → ℝ) (d : ℝ) : Finset Bond :=
  B.filter fun e => |t e.1| < d ∨ |t (target e)| < d

theorem abs_axis (a : Fin N) (σ : Pattern N Λ) (x : Site) : |axis a σ x| ≤ 1 := by
  unfold axis
  split
  · rename_i hx
    exact (PiLp.norm_apply_le (σ ⟨x,hx⟩).val a).trans_eq (norm_eq_of_mem_sphere (σ ⟨x,hx⟩))
  · norm_num

theorem card_bonds (Λ : Finset Site) : (bonds Λ).card ≤ Λ.card * 3 := by
  have hs : bonds Λ ⊆ Λ ×ˢ (univ : Finset (Fin 3)) := by
    intro e he
    exact mem_product.mpr ⟨(mem_filter.mp he).2.1, mem_univ _⟩
  exact (card_le_card hs).trans_eq (by rw [card_product, card_univ, Fintype.card_fin])

theorem prob_le (hβ : 0 ≤ β) (hd : 0 < d) (ht : ∀ x, |t x| ≤ 1) (he : e ∈ weak B t d) :
    prob β t e ≤ 2 * β * d := by
  have h : t e.1 * t (target e) ≤ d := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    rcases (mem_filter.mp he).2 with hx | hy
    · exact (mul_le_of_le_one_right (abs_nonneg _) (ht _)).trans hx.le
    · exact (mul_le_of_le_one_left (abs_nonneg _) (ht _)).trans hy.le
  have hs := mul_le_mul_of_nonneg_left (max_le h hd.le) (by positivity : 0 ≤ 2 * β)
  unfold prob
  linarith only [hs, Real.add_one_le_exp (-(2 * β * max (t e.1 * t (target e)) 0))]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost
end
