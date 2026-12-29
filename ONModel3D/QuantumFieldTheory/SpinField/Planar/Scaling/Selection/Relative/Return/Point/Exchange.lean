module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Connect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exchange two mobile labels against a prescribed mark. Restrict
both labels to the same large set chosen for that mark before
estimating their product. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point

open NonGaussian.Bridge
open Thermal.Length.Arrival
open Current.Twist.Row Current.Twist.Row.Label Current.Twist.Row.Label.Diagonal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {D B F : Finset α} {P : α → I} {i : α}
    {x y : I} {K g b : ℝ}

private theorem exchange_sum (S : Finset α) (P : α → I) (x y u : I) :
    pairs G q S P x y * response G q y u ≤
      2 * (∑ j ∈ S, four G x y u (P j) q) * ∑ j ∈ S, response G q y (P j) := by
  have ht := Finset.sum_le_sum (s := S) fun a _ =>
    Finset.sum_le_sum (s := S) fun d _ => Jump.exchange G q x y (P a) (P d) u
  have he (v : I) : four G x y v u q = four G x y u v q := by
    rw [four,four,add_comm (Pi.single v 1)]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at ht
  unfold pairs
  exact ht.trans_eq (by ring)

theorem many (h : Diagonal.Local G q D P B K g b) (hi : i ∈ D)
    (hy : 0 < response G q y (P i)) (x : I) :
    ∃ F ⊆ D, (D.card:ℝ) ≤ 2*F.card ∧
      pairs G q F P x y * b ≤
        8*K*foldCost K * D.card^2 * g * four G x y (P i) (P i) q := by
  obtain ⟨F,hf,hsize,hs⟩ := h.restrict hi hy x
  refine ⟨F,hf,by linarith only [hsize,Nat.cast_nonneg (α := ℝ) F.card],?_⟩
  have ha := h.external (h.inside hi) (hf.trans h.inside) y
  have h₁ := exchange_sum (G := G) (q := q) F P x y (P i)
  have h₂ := mul_le_mul hs ha
    (Finset.sum_nonneg fun _ _ => response_nonneg ..)
    (mul_nonneg (mul_nonneg (mul_nonneg (foldCost_pos h.one).le h.card_pos.le)
      h.positive.le) (four_nonneg ..))
  apply le_of_mul_le_mul_right _ hy
  linarith only [mul_le_mul_of_nonneg_right h₁ h.double.le, h₂]

theorem row_compare (h : Diagonal.Local G q D P B K g b)
    (hf : F ⊆ D) (hs : (D.card:ℝ) ≤ 2*F.card) (x : I) :
    (∑ i ∈ D, response G q x (P i)) / D.card ≤
      16*K * ((∑ i ∈ F, response G q x (P i)) / F.card) := by
  have hd := h.card_pos
  have hp : 0 < (F.card:ℝ) := by linarith only [hd,hs]
  have ht := h.mean_on hf (by linarith only [hs,hp]) x
  rw [← mul_div_assoc,div_le_div_iff₀ hd hp]
  exact mul_le_mul ht (Nat.cast_le.mpr (Finset.card_le_card hf)) hp.le
    ((Finset.sum_nonneg fun _ _ => response_nonneg ..).trans ht)

theorem product_compare (h : Diagonal.Local G q D P B K g b)
    (hf : F ⊆ D) (hs : (D.card:ℝ) ≤ 2*F.card) (x y : I) :
    product G q x y D P ≤ (16*K)^2 * product G q x y F P := by
  rw [product_eq,product_eq]
  have hn (v : I) : 0 ≤ (∑ i ∈ D, response G q v (P i)) / D.card :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) h.card_pos.le
  exact (mul_le_mul (row_compare h hf hs x) (row_compare h hf hs y) (hn y)
    ((hn x).trans (row_compare h hf hs x))).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point
