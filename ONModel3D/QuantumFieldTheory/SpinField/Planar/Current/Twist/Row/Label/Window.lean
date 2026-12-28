module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Clock

/-! The two labels are sampled independently. Each site of the
window carries its own near block and remote block. Only the
product of the two sizes enters the cost of a damaged block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label

open NonGaussian.Bridge
open Scaling.Thermal.Length.Weak.Loss (damage)

variable {I E α : Type} [Fintype I] [Fintype E]
    (G : Graph I E) (q : I → ℝ) (P : α → I)

def rectangle (B V : Finset α) (r : I → ℝ) : ℝ :=
  (∑ u ∈ B, ∑ w ∈ V, response G r (P w) (P u)) / ((B.card:ℝ) * V.card)

structure Window (D : Finset α) (K : ℝ) where
  near : α → Finset α
  far : α → Finset α
  first : ∀ i ∈ D, near i ⊆ D
  second : ∀ i ∈ D, far i ⊆ D
  left : ∀ i ∈ D, (near i).Nonempty
  right : ∀ i ∈ D, (far i).Nonempty
  size : ∀ i ∈ D, (D.card:ℝ)^2 ≤ K * ((near i).card * ((far i).card:ℝ))

variable {D : Finset α} {K : ℝ} (W : Window D K)

def marked (r : I → ℝ) : ℝ :=
  ∑ i ∈ D, (q (P i) - r (P i)) * rectangle G P (W.near i) (W.far i) r

theorem continuous_rectangle (B V : Finset α) : Continuous (rectangle G P B V) :=
  (continuous_finsetSum _ fun _ _ =>
    continuous_finsetSum _ fun _ _ => continuous_response ..).div_const _

theorem continuous_marked : Continuous (marked G q P W) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_const.sub (continuous_apply _)).mul (continuous_rectangle ..)

theorem marked_nonneg {r : I → ℝ} (hr : r ≤ q) : 0 ≤ marked G q P W r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sub_nonneg.mpr (hr _))
    (div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      response_nonneg ..) (by positivity))

theorem rectangle_lower {B V : Finset α} (hl : B.Nonempty) (hr : V.Nonempty) {m : ℝ}
    (h : ∀ u ∈ B, ∀ w ∈ V, m ≤ response G q (P w) (P u)) : m ≤ rectangle G P B V q := by
  rw [rectangle, le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hl.card_pos) (Nat.cast_pos.mpr hr.card_pos))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun u hu => Finset.sum_le_sum (h u hu))
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  ring

theorem rectangle_drop {r : I → ℝ} (hr : r ≤ q) {i : α} (hi : i ∈ D) :
    (D.card:ℝ)^2 * (rectangle G P (W.near i) (W.far i) q -
      rectangle G P (W.near i) (W.far i) r) ≤ K * damage G q D P r := by
  let a := fun w u => response G q (P w) (P u) - response G r (P w) (P u)
  have ha (w u) : 0 ≤ a w u := sub_nonneg.mpr (response_mono G hr _ _)
  have hp : 0 < ((W.near i).card:ℝ) * (W.far i).card :=
    mul_pos (Nat.cast_pos.mpr (W.left i hi).card_pos) (Nat.cast_pos.mpr (W.right i hi).card_pos)
  have hd : 0 ≤ K := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (W.size i hi)) hp
  have hn : (∑ u ∈ W.near i, ∑ w ∈ W.far i, a w u) ≤ damage G q D P r := by
    rw [Finset.sum_comm]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun w => ∑ u ∈ D, a w u)
      (W.second i hi) (fun _ _ _ => Finset.sum_nonneg fun _ _ => ha _ _))
    exact Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg
      (W.first i hi) (fun _ _ _ => ha _ _)
  simp only [rectangle, ← sub_div, ← Finset.sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_right (W.size i hi) (div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ha _ _) hp.le)) ?_
  rw [mul_assoc, mul_div_cancel₀ _ hp.ne']
  exact mul_le_mul_of_nonneg_left hn hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label
end
