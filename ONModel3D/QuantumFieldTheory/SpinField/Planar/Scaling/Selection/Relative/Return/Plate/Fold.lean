module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two observed labels lie on a plane. We select partners in
the full volume, as in the diagonal comparison, and use a planar
row bound only when summing the two original labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open NonGaussian.Bridge
open Thermal.Length.Arrival
open Current.Twist.Row Current.Twist.Row.Label Current.Twist.Row.Label.Diagonal
open Finset

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {D B S : Finset α} {P : α → I}
    {K g b H : ℝ} {i j : α} {x y : I}

private theorem comparison (h : Diagonal.Local G q D P B K g b)
    (hy : 0 < ∑ u ∈ D, response G q y (P u)) (hi : i ∈ D) (hj : j ∈ D) (x : I) :
    four G x y (P i) (P j) q * b * (∑ u ∈ D, response G q y (P u)) ≤
      16*K*(foldCost K * D.card * g) *
        (four G x y (P i) (P i) q * response G q y (P j) +
         four G x y (P j) (P j) q * response G q y (P i)) := by
  classical
  have hp (u) (hu : u ∈ D) : 0 < response G q y (P u) :=
    pos_of_mul_pos_right (hy.trans_le (h.external (h.inside hu) h.inside y))
      (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) h.card_pos.le)
  obtain ⟨F,hf,h₁,hFi⟩ := h.restrict hi (hp i hi) x
  obtain ⟨T,ht,h₂,hTj⟩ := h.restrict hj (hp j hj) x
  have hc : (D.card:ℝ) ≤ 4*(F∩T).card := by
    have hu : ((F∪T).card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card (union_subset hf ht))
    have he := congrArg (Nat.cast : ℕ → ℝ) (card_union_add_card_inter F T)
    rw [Nat.cast_add,Nat.cast_add] at he
    linarith only [hu,he,h₁,h₂]
  have hz := h.mean_on ((show F∩T ⊆ F from inter_subset_left).trans hf) hc y
  have hh := sum_le_sum (s := F∩T) fun u _ => Jump.exchange G q x y (P i) (P j) (P u)
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul] at hh
  have h₃ := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (show F ∩ T ⊆ F from inter_subset_left) (fun _ _ _ => four_nonneg ..)) (response_nonneg ..))
    (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
      (show F ∩ T ⊆ T from inter_subset_right) (fun _ _ _ => four_nonneg ..)) (response_nonneg ..)))
  have h₄ := mul_le_mul_of_nonneg_left hz (four_nonneg G x y (P i) (P j) q)
  rw [mul_left_comm] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_left h₃
    (mul_nonneg (by norm_num) h.pos.le))
  have h₆ := add_le_add
    (mul_le_mul_of_nonneg_right hFi (response_nonneg G q y (P j)))
    (mul_le_mul_of_nonneg_right hTj (response_nonneg G q y (P i)))
  linarith only [mul_le_mul_of_nonneg_right h₅ h.double.le,
    mul_le_mul_of_nonneg_left h₆ (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) h.pos.le)]

theorem row_restrict (h : Diagonal.Local G q D P B K g b) (hs : S ⊆ D) (hH : 0 ≤ H)
    (hr : ∀ j ∈ S, (∑ u ∈ S, response G q (P u) (P j)) ≤ H * S.card * g) (y : I) :
    (D.card:ℝ) * (∑ u ∈ S, response G q y (P u)) ≤
      4 * H * S.card * ∑ u ∈ D, response G q y (P u) := by
  have hm := hs.trans h.inside
  have hp := h.positive
  have he := sum_le_sum (s := D) fun u hu =>
    Diagonal.mean G q S P (h.injective.mono hm) (fun v hv => h.full v (hm hv))
      (P u) y (h.full _ (h.inside hu)) hp (by positivity : 0 ≤ H * S.card * g)
      (fun v hv => h.lower _ (h.inside hu) _ (hm hv)) hr
  rw [sum_const,nsmul_eq_mul,← mul_sum] at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he]

theorem folded (h : Diagonal.Local G q D P B K g b) (hs : S ⊆ D) (hH : 0 ≤ H)
    (hr : ∀ j ∈ S, (∑ u ∈ S, response G q (P u) (P j)) ≤ H * S.card * g) (x y : I) :
    pairs G q S P x y * b ≤
      128*K*foldCost K*H * S.card * g * diagonal G q S P x y := by
  have hk := h.pos
  have hg := h.positive
  have hl := foldCost_pos h.one
  have hd : 0 ≤ diagonal G q S P x y := sum_nonneg fun _ _ => four_nonneg ..
  have hn : 0 ≤ ∑ u ∈ D, response G q y (P u) := sum_nonneg fun _ _ => response_nonneg ..
  rcases hn.eq_or_lt with hz|hp
  · have hy (j) (hj : j ∈ S) : response G q y (P j) = 0 :=
      le_antisymm ((single_le_sum (f := fun u => response G q y (P u))
        (fun _ _ => response_nonneg ..) (hs hj)).trans_eq hz.symm) (response_nonneg ..)
    have he : pairs G q S P x y = 0 := by
      refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
      have hh := Jump.wick G q x y (P i) (P j)
      rw [response_comm G q (P j) y,response_comm G q (P i) y,hy _ hj,hy _ hi,
        mul_zero,mul_zero,add_zero] at hh
      exact le_antisymm hh (four_nonneg ..)
    rw [he,zero_mul]
    positivity
  have hc := sum_le_sum (s := S) fun i hi => sum_le_sum (s := S) fun j hj =>
    comparison h hp (hs hi) (hs hj) x
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hc
  have he := mul_le_mul_of_nonneg_left (row_restrict h hs hH hr y)
    (by positivity : 0 ≤ 32*K*foldCost K*g*diagonal G q S P x y)
  apply le_of_mul_le_mul_right _ hp
  unfold pairs diagonal
  unfold diagonal at he
  linarith only [hc,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
