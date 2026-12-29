module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Term
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Shell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Volume estimate on the exterior annulus

One power of the cube volume cancels the local prediction budget.
The nine tensor entries are counted before taking the absolute bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Finset
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {m : ℕ} {X Y : ℝ}

theorem offsets_card (hm : 1 ≤ m) :
    ((offsets (64*m)).card : ℝ) ≤ 300^3*(m:ℝ)^3 := by
  refine (Nat.cast_le.mpr (card_le_card (show offsets (64*m) ⊆ box (2*(64*m)+1)
    from sdiff_subset))).trans ?_
  rw [box_card,← mul_pow, Nat.cast_pow]
  have h : ((2*(2*(64*m)+1)+1:ℕ):ℝ) ≤ 300 * (m:ℝ) := by
    exact_mod_cast (by omega : 2*(2*(64*m)+1)+1 ≤ 300*m)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) h 3

theorem shell_bound (hm : 1 ≤ m) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (K f : Fin 3 → Fin 3 → Site → ℝ)
    (hk : ∀ z ∈ offsets (64*m), ∀ i j, |K i j z| ≤ X)
    (hf : ∀ z ∈ offsets (64*m), ∀ i j, |f i j z| ≤ Y / (m:ℝ)^3) :
    |∑ z ∈ offsets (64*m), ∑ j, ∑ i, K i j z * f i j z| ≤ 9 * 300^3 * X * Y := by
  let T := X * (Y/(m:ℝ)^3)
  have hb (z) (hz : z ∈ offsets (64*m)) (i j) :
      |K i j z * f i j z| ≤ T := by
    rw [abs_mul]
    exact mul_le_mul (hk z hz i j) (hf z hz i j) (abs_nonneg _) hX
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z hz =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hb z hz i j))).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  refine (mul_le_mul_of_nonneg_right (offsets_card hm) (by unfold T; positivity)).trans_eq ?_
  unfold T
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
