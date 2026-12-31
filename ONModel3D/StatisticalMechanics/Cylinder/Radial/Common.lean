module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Window
import Mathlib.Tactic

/-! One logarithmic cutoff for the two estimates. At the upper end of
the enlarged window even the shortest prism has volume at least the
total field, so the field per site is at most one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open Filter
open Cylinder.Sign (Space period)
open Cylinder.Resistance (wide Estimate)

variable {N : ℕ+} {β : ℝ} {r : ℕ} [NeZero r]

theorem wide_le_volume (r : ℕ) [NeZero r] (L : ℕ+) :
    wide L ≤ (Fintype.card (Space r L) : ℝ) := by
  have hL : (1:ℝ) ≤ L.val := by exact_mod_cast L.pos
  have hr : (1:ℝ) ≤ r := by exact_mod_cast NeZero.pos r
  rw [wide,Shape.card_period]
  calc
    _ ≤ (L.val:ℝ)^2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_self_iff.mpr (.inr hL)) (Nat.cast_nonneg _)
    _ ≤ (L.val:ℝ)^3 := pow_le_pow_right₀ hL (by decide)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hr

theorem common (hr : Estimate N β r wide) (ht : TailOn N β r wide) :
    ∃ C K J : ℝ, 0 < C ∧ 0 < K ∧ 0 < J ∧ ∀ᶠ L in Shape.widths,
      ∀ H ∈ Set.Icc (C * Real.log L.val) (wide L),
        let p := period r L
        let h := H / Fintype.card (Space r L)
        1 ≤ H ∧ |h| ≤ 1 ∧
          Resistance (Ghost.law N β p h) β h p (Sign.field β p h) (Sign.conduct β p h) K ∧
          Conditional.Tail (Ghost.law N β p h) (Sign.action β p h) J := by
  obtain ⟨A,K,_,hK,he⟩ := hr
  obtain ⟨B,J,_,hJ,hf⟩ := ht
  let C := max 1 (max A B)
  have hC : 1 ≤ C := le_max_left ..
  refine ⟨C,K,J,zero_lt_one.trans_le hC,hK,hJ,?_⟩
  filter_upwards [he,hf,(Real.tendsto_log_atTop.comp Skew.width_limit).eventually_ge_atTop 1]
    with L hR hT hl H hH
  change 1 ≤ Real.log L.val at hl
  have h₁ := (one_le_mul_of_one_le_of_one_le hC hl).trans hH.1
  have hh : 0 < H / (Fintype.card (Space r L) : ℝ) :=
    div_pos (zero_lt_one.trans_le h₁) (by positivity)
  have hlow {a : ℝ} (ha : a ≤ max A B) : a * Real.log L.val ≤ H :=
    (mul_le_mul_of_nonneg_right (ha.trans (le_max_right ..)) (zero_le_one.trans hl)).trans hH.1
  refine ⟨h₁,?_,hR _ hh ?_,hT H ⟨hlow (le_max_right ..),hH.2⟩⟩
  · rw [abs_of_pos hh]
    exact (div_le_one (by positivity)).mpr (hH.2.trans (wide_le_volume r L))
  · rw [div_mul_cancel₀ _ (by positivity : (Fintype.card (Space r L) : ℝ) ≠ 0)]
    exact ⟨hlow (le_max_left ..),hH.2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
