module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Common
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Block
import ONModel3D.StatisticalMechanics.Cylinder.Shape.Drive
import Mathlib.Tactic

/-! The physical shape window fits the common range of total fields.
The same integer smoothing length works for every field at a given width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block

open Filter
open Sign (Space period)
open Resistance (wide Estimate)
open Excess (lower upper)
open Shape (widths width_pos)

def side (L : ℕ+) := ⌊(L.val:ℝ) ^ (9/10:ℝ)⌋₊

theorem side_bounds (L : ℕ+) :
    0 < side L ∧ (L.val:ℝ) ^ (9/10:ℝ) ≤ 2 * side L ∧
      (side L:ℝ) ≤ (L.val:ℝ) ^ (9/10:ℝ) ∧ side L ≤ L.val := by
  have hl : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
  have h1 := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 9/10)
  have hs : 0 < side L := Nat.floor_pos.mpr h1
  have hs' : 1 ≤ (side L:ℝ) := by exact_mod_cast hs
  refine ⟨hs,?_,Nat.floor_le (zero_le_one.trans h1),Nat.floor_le_of_le ?_⟩
  · exact (Nat.lt_floor_add_one _).le.trans (by change (side L:ℝ) + 1 ≤ _; linarith)
  · exact (Real.rpow_le_rpow_of_exponent_le hl (by norm_num : (9/10:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)

variable {N : ℕ+} {β ρ m δ C : ℝ} {r : ℕ} [NeZero r]

theorem window (r : ℕ) [NeZero r] (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/2) (hC : 0 < C) :
    ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
      Shape.field L ρ m t * Fintype.card (Space r L) ∈
        Set.Icc (C * Real.log L.val) (wide L) := by
  have hp := Shape.drive_pos hρ hm r
  have hg := (tendsto_rpow_atTop (sub_pos.mpr hd)).comp Skew.width_limit
  filter_upwards [Radial.log_le hC hp (by linarith : 0 < 1 - δ),
    hg.eventually_ge_atTop (2 * Shape.drive ρ m r)] with L hl hu t ht
  change 2 * Shape.drive ρ m r ≤ (L.val:ℝ) ^ (1/2 - δ) at hu
  rw [Real.rpow_sub (width_pos L), ← Real.sqrt_eq_rpow,
    le_div_iff₀ (Real.rpow_pos_of_pos (width_pos L) _)] at hu
  rw [Shape.field_eq, mul_right_comm _ t, Shape.scale_card, mul_assoc]
  constructor
  · rw [← Shape.width_weight] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.1
      (width_pos L).le) hp.le)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht.2
      (width_pos L).le) hp.le).trans ?_
    unfold upper wide
    linarith only [mul_le_mul_of_nonneg_left hu (width_pos L).le]

theorem data (hρ : 0 < ρ) (hm : 0 < m) (hd : δ < 1/2)
    (hr : Estimate N β r wide) (ht : Radial.TailOn N β r wide) :
    ∃ K J : ℝ, 0 < K ∧ 0 < J ∧ ∀ᶠ L in widths,
      ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
        let p := period r L
        let h := Shape.field L ρ m t
        let μ := Shape.ensemble N L β ρ m r t
        1 ≤ h * Fintype.card (Space r L) ∧ |h| ≤ 1 ∧
          Radial.Resistance μ β h p (Sign.field β p h) (Sign.conduct β p h) K ∧
          Conditional.Tail μ (Sign.action β p h) J := by
  obtain ⟨C,K,J,hC,hK,hJ,he⟩ := Radial.common hr ht
  refine ⟨K,J,hK,hJ,?_⟩
  filter_upwards [he,window r hρ hm hd hC] with L hL hw t hT
  have h := hL _ (hw t hT)
  dsimp only at h
  rw [mul_div_cancel_right₀ _ (by positivity : (Fintype.card (Space r L) : ℝ) ≠ 0)] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Block
end
