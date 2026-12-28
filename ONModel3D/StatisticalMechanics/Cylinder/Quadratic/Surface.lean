module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Definition
import Mathlib.Tactic

/-! Translation by a coordinate vector costs only two shells of the cube.
This bound is independent of the law being averaged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open MeasureTheory Filter Finset
open Typical (cube cube_card cube_nonempty mem_cube)
open scoped Topology ENNReal

variable {N : ℕ+} {n : ℕ}

theorem surface (hn : 1 ≤ n) {B : Finset Site} (hb : B ⊆ cube (n+1)) (hc : B.card = n^3)
    {C : ℝ} (hc₀ : 0 ≤ C) {f : Site → ℝ} (hf : ∀ i, ‖f i‖ ≤ C) :
    ‖(∑ i ∈ cube (n+1), f i) - ∑ i ∈ B, f i‖ ≤ 7 * C * (n:ℝ)^2 := by
  rw [← Finset.sum_sdiff hb, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hf i).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hb,
    Nat.cast_sub (card_le_card hb), cube_card, hc]
  push_cast
  have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hc₀) (le_of_eq
    (show 7 * (n:ℝ)^2 * C = 7 * C * (n:ℝ)^2 by ring))
  nlinarith only [h, sq_nonneg ((n:ℝ)-1)]

theorem surface_shift (hn : 1 ≤ n) {C : ℝ} (hc₀ : 0 ≤ C) {f : Site → ℝ}
    (hf : ∀ i, ‖f i‖ ≤ C) (k : Fin 3) :
    ‖(∑ i ∈ cube n, f (i + Pi.single k 1)) - ∑ i ∈ cube n, f i‖ ≤ 14 * C * (n:ℝ)^2 := by
  let e : Site ↪ Site := (Equiv.addRight (Pi.single k 1)).toEmbedding
  have h₁ : cube n ⊆ cube (n+1) := by
    intro i hi
    refine mem_cube.mpr fun j => ?_
    have h := mem_cube.mp hi j
    omega
  have h₂ : (cube n).map e ⊆ cube (n+1) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    refine mem_cube.mpr fun j => ?_
    change 0 ≤ (x + Pi.single k 1 : Site) j ∧ (x + Pi.single k 1 : Site) j < ((n + 1 : ℕ) : ℤ)
    have h := mem_cube.mp hx j
    rw [Pi.add_apply, Pi.single_apply]
    split <;> omega
  have h₃ := surface hn h₁ (cube_card n) hc₀ hf
  have h₄ := surface hn h₂ ((card_map _).trans (cube_card n)) hc₀ hf
  rw [sum_map, norm_sub_rev] at h₄
  have h := norm_sub_le_norm_sub_add_norm_sub
    (∑ i ∈ cube n, f (e i)) (∑ i ∈ cube (n+1), f i) (∑ i ∈ cube n, f i)
  exact h.trans ((add_le_add h₄ h₃).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
