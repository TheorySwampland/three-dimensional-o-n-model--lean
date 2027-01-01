module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial.Letter
import Mathlib.Tactic.Linarith

/-! A product of prices on one assignment has an error bounded by the number of selected sites times the one-letter error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial

open Finset Filter Metric
open Shield.Frontier.Letter.Activation.Record (priceWord)
open scoped Classical Topology
variable {A : Type} [MeasurableSpace A]
    {X Y U : Finset Site} {T T' : Tilt A}
    {δ K s C ε : ℝ} {ξ : ℂ} {k i : ℕ}

theorem product_error {I : Type} (S : Finset I) {f g : I → ℂ}
    (hf : ∀ i ∈ S, ‖f i‖ ≤ 1) (hg : ∀ i ∈ S, ‖g i‖ ≤ 1)
    (he : ∀ i ∈ S, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ S, f i) - ∏ i ∈ S, g i‖ ≤ S.card * ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hfx (j) (hj : j ∈ S) := hf j (mem_insert_of_mem hj)
    have hgx (j) (hj : j ∈ S) := hg j (mem_insert_of_mem hj)
    have hh := ih hfx hgx (fun j hj => he j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,add_comm (_ * ε)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ S, f j) _).trans ?_
    rw [← sub_mul,← mul_sub,norm_mul,norm_mul,norm_prod]
    exact add_le_add
      ((mul_le_of_le_one_right (norm_nonneg _)
        (prod_le_one₀ (fun _ _ => norm_nonneg _) hfx)).trans (he _ (mem_insert_self ..)))
      ((mul_le_of_le_one_left (norm_nonneg _) (hg _ (mem_insert_self ..))).trans hh)

theorem letter_small (hd : T.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ) (x : Site) (w : A) :
    ‖T.u x w ξ‖ ≤ 1 := by
  refine (hd.bound x w ξ hξ).trans ((mul_le_mul_of_nonneg_left
    (mem_ball_zero_iff.mp hξ).le hd.price).trans (hd.small.trans ?_))
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)]

theorem word_error (hd : T.Disk δ K) (hd' : T'.Disk δ K) (hξ : ξ ∈ ball (0:ℂ) δ)
    (w : ↥Y → A) (he : ∀ i ∈ Y, ∀ a, ‖T.u i a ξ - T'.u i a ξ‖ ≤ ε) :
    ‖priceWord T Y w ξ - priceWord T' Y w ξ‖ ≤ Y.card * ε := by
  refine (product_error (f := fun i : ↥Y => T.u i.val (w i) ξ)
    (g := fun i => T'.u i.val (w i) ξ) univ
    (fun _ _ => letter_small hd hξ _ _) (fun _ _ => letter_small hd' hξ _ _)
    (fun i _ => he _ i.property (w i))).trans_eq ?_
  rw [card_univ,Fintype.card_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Monomial
end
