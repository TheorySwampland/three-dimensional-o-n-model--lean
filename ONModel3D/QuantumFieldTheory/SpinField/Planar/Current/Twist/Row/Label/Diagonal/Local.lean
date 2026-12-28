module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Trace

/-! Local input for the double background estimate. No endpoint
of the eventual bridge occurs in these hypotheses. The larger set
contains the separated pairs even for a mark on the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]

/-- A set of legs separated from the mark, with the three-point
lower bound required only after summing the two labels. -/
structure Spread (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (B : Finset α) (K g b : ℝ) (i : α) (V : Finset α) : Prop where
  inside : V ⊆ B
  cover : ∃ F ⊆ D, F ⊆ V ∧ 3 * (D.card:ℝ) ≤ 4 * F.card
  leg : ∀ u ∈ V, response G q (P u) (P i) ≤ K * g
  upper : ∀ u ∈ V, ∀ v ∈ V, four G (P u) (P v) (P i) (P i) q ≤ K * g * b
  mass : (D.card:ℝ)^2 * g * b ≤ K *
    ∑ u ∈ V, ∑ v ∈ V, four G (P u) (P v) (P i) (P i) q

/-- The ordinary lower bound is the unit used for the row sum.
A fixed change in this unit is absorbed by the constants. -/
structure Local (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (B : Finset α) (K g b : ℝ) : Prop where
  one : 1 ≤ K
  positive : 0 < g
  double : 0 < b
  nonempty : D.Nonempty
  inside : D ⊆ B
  size : (B.card:ℝ) ≤ K * D.card
  injective : Set.InjOn P B
  full : ∀ u ∈ B, q (P u) = 1
  lower : ∀ u ∈ B, ∀ v ∈ B, g ≤ response G q (P u) (P v)
  row : ∀ u ∈ B, (∑ v ∈ B, response G q (P u) (P v)) ≤ K * (D.card:ℝ) * g
  spread : ∀ i ∈ D, ∃ V, Spread G q D P B K g b i V

variable {G : Graph I E} {q : I → ℝ} {D B S : Finset α} {P : α → I} {K g b : ℝ}
    {i : α} (h : Local G q D P B K g b)

namespace Local

include h

theorem pos : 0 < K := zero_lt_one.trans_le h.one

theorem card_pos : 0 < (D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h.nonempty)

theorem small (hs : S ⊆ B) : (S.card:ℝ) ≤ K * D.card :=
  (Nat.cast_le.mpr (Finset.card_le_card hs)).trans h.size

theorem sum (hi : i ∈ B) (hs : S ⊆ B) :
    (∑ a ∈ S, response G q (P i) (P a)) ≤ K * (D.card:ℝ) * g :=
  (Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => response_nonneg ..).trans (h.row i hi)

theorem col (hi : i ∈ B) (hs : S ⊆ B) :
    (∑ a ∈ S, response G q (P a) (P i)) ≤ K * (D.card:ℝ) * g :=
  (Finset.sum_congr rfl fun a _ => response_comm G q (P a) (P i)).trans_le (h.sum hi hs)

theorem external (hi : i ∈ B) (hs : S ⊆ B) (y : I) :
    (∑ a ∈ S, response G q y (P a)) ≤ 4 * K * (D.card:ℝ) * response G q y (P i) := by
  have hm := mul_nonneg (mul_nonneg h.pos.le h.card_pos.le) h.positive.le
  have t := mean G q S P (h.injective.mono hs) (fun a ha => h.full a (hs ha))
    (P i) y (h.full i hi) h.positive hm
    (fun a ha => h.lower i hi a (hs ha)) (fun a ha => h.col (hs ha) hs)
  exact le_of_mul_le_mul_left (t.trans_eq (by ring)) h.positive

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
