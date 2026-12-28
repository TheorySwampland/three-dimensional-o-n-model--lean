module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Background

/-! The common part of two sets of admissible partners suffices to
exchange the second label. The cost of the original labels is averaged
with their actual exterior responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge
open Scaling.Thermal.Length.Arrival (four four_nonneg)

def cost (K : ℝ) := 32 * K * foldCost K

variable {α : Type} {D F T : Finset α} {K g b : ℝ}

theorem cost_pos (hk : 1 ≤ K) : 0 < cost K :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hk)) (foldCost_pos hk)

private theorem overlap [DecidableEq α] (hf : F ⊆ D) (ht : T ⊆ D)
    (h₁ : 5 * (D.card:ℝ) ≤ 8 * F.card) (h₂ : 5 * (D.card:ℝ) ≤ 8 * T.card) :
    (D.card:ℝ) ≤ 4 * (F ∩ T).card := by
  have hu : ((F ∪ T).card:ℝ) ≤ D.card :=
    Nat.cast_le.mpr (Finset.card_le_card (Finset.union_subset hf ht))
  have he := congrArg (Nat.cast : ℕ → ℝ) (Finset.card_union_add_card_inter F T)
  rw [Nat.cast_add, Nat.cast_add] at he
  linarith only [hu,he,h₁,h₂]

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {B : Finset α} {P : α → I}
    {i j : α} {y : I} (h : Local G q D P B K g b)

namespace Local
include h

theorem restrict (hi : i ∈ D) (hy : 0 < response G q y (P i)) (x : I) :
    ∃ F ⊆ D, 5 * (D.card:ℝ) ≤ 8 * F.card ∧
      (∑ j ∈ F, four G x y (P i) (P j) q) * b ≤
        foldCost K * (D.card:ℝ) * g * four G x y (P i) (P i) q := by
  obtain ⟨V,s⟩ := h.spread i hi
  obtain ⟨U,hu,hv,hsize⟩ := s.cover
  let W := U.filter fun j => response G q y (P j) ≤ cap K * response G q y (P i)
  have hw : W ⊆ U := Finset.filter_subset _ _
  have hl := loss_pos h.one
  refine ⟨W, hw.trans hu, ?_, h.fold hi s hy (hw.trans hv)
    (fun a ha => (Finset.mem_filter.mp ha).2) x⟩
  have hh : loss K * U.card ≤ loss K * W.card + D.card :=
    trim U (fun j => response G q y (P j)) h.one hy (fun _ _ => response_nonneg ..)
      (h.external (h.inside hi) (hu.trans h.inside) y)
  apply le_of_mul_le_mul_left _ hl
  linarith only [hh, mul_le_mul_of_nonneg_left hsize hl.le,
    mul_le_mul_of_nonneg_right (loss_lower h.one) h.card_pos.le]

theorem mean_on (hf : F ⊆ D) (hc : (D.card:ℝ) ≤ 4 * F.card) (y : I) :
    (∑ i ∈ D, response G q y (P i)) ≤ 16 * K * ∑ i ∈ F, response G q y (P i) := by
  have hl := Finset.sum_le_sum (s := F) fun i hi =>
    h.external (h.inside (hf hi)) h.inside y
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hl
  apply le_of_mul_le_mul_left _ h.card_pos
  have hn : 0 ≤ ∑ i ∈ D, response G q y (P i) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  linarith only [hl, mul_le_mul_of_nonneg_right hc hn]

private theorem compare (x : I) (hy : 0 < ∑ u ∈ D, response G q y (P u))
    (hi : i ∈ D) (hj : j ∈ D) :
    four G x y (P i) (P j) q * b * (∑ u ∈ D, response G q y (P u)) ≤
      16 * K * (foldCost K * (D.card:ℝ) * g) *
        (four G x y (P i) (P i) q * response G q y (P j) +
          four G x y (P j) (P j) q * response G q y (P i)) := by
  classical
  have hh (u) (hu : u ∈ D) : 0 < response G q y (P u) :=
    pos_of_mul_pos_right (hy.trans_le (h.external (h.inside hu) h.inside y))
      (mul_nonneg (mul_nonneg (by norm_num) h.pos.le) h.card_pos.le)
  obtain ⟨F,hf,hfc,hFi⟩ := h.restrict hi (hh i hi) x
  obtain ⟨T,ht,htc,hTj⟩ := h.restrict hj (hh j hj) x
  have hf' : F ∩ T ⊆ F := Finset.inter_subset_left
  have ht' : F ∩ T ⊆ T := Finset.inter_subset_right
  have hz := h.mean_on (hf'.trans hf) (overlap hf ht hfc htc) y
  let M (a u : α) := four G x y (P a) (P u) q
  let A (u : α) := response G q y (P u)
  have hm (a u) : 0 ≤ M a u := four_nonneg ..
  have ha (u) : 0 ≤ A u := response_nonneg ..
  have he : M i j * (∑ u ∈ F ∩ T, A u) ≤
      (∑ u ∈ F, M i u) * A j + (∑ u ∈ T, M j u) * A i := by
    have hs := Finset.sum_le_sum (s := F ∩ T) fun u _ =>
      Jump.exchange G q x y (P i) (P j) (P u)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
    exact hs.trans (add_le_add (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg hf' fun u _ _ => hm i u) (ha j))
      (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg ht' fun u _ _ => hm j u) (ha i)))
  have hp := h.pos
  have h₀ := mul_le_mul_of_nonneg_left hz (hm i j)
  rw [mul_left_comm (M i j)] at h₀
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left he (show 0 ≤ 16*K by positivity))
  have h₂ := add_le_add (mul_le_mul_of_nonneg_right hFi (ha j))
    (mul_le_mul_of_nonneg_right hTj (ha i))
  have h₃ := mul_le_mul_of_nonneg_right h₁ h.double.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 16*K by positivity)
  unfold M A at h₃
  unfold A at h₄
  linarith only [h₃, h₄]

theorem bound (x y : I) :
    pairs G q D P x y * b ≤ cost K * (D.card:ℝ) * g * diagonal G q D P x y := by
  have hn : 0 ≤ ∑ u ∈ D, response G q y (P u) :=
    Finset.sum_nonneg fun _ _ => response_nonneg ..
  rcases hn.eq_or_lt with h₀ | hp
  · have hz (u) (hu : u ∈ D) : response G q y (P u) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun a => response G q y (P a))
        (fun _ _ => response_nonneg ..) hu).trans_eq h₀.symm) (response_nonneg ..)
    have he : pairs G q D P x y = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      have hw := Jump.wick G q x y (P i) (P j)
      rw [response_comm G q (P i) y, response_comm G q (P j) y, hz i hi, hz j hj,
        mul_zero, mul_zero, add_zero] at hw
      exact le_antisymm hw (four_nonneg ..)
    rw [he, zero_mul]
    exact mul_nonneg (mul_nonneg (mul_nonneg (cost_pos h.one).le h.card_pos.le) h.positive.le)
      (Finset.sum_nonneg fun _ _ => four_nonneg ..)
  have ht := Finset.sum_le_sum (s := D) fun i hi =>
    Finset.sum_le_sum (s := D) fun j hj => h.compare x hp hi hj
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at ht
  apply le_of_mul_le_mul_right _ hp
  unfold pairs cost diagonal
  exact ht.trans_eq (by ring)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
