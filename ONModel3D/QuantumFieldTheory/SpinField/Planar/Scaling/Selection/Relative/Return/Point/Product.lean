module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Point.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Interior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quadratic lower bound at every intact mark. Apply the two-copy
inequality on the large set selected for this very mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point

open NonGaussian.Bridge
open Thermal.Length.Arrival
open Current.Twist.Row Current.Twist.Row.Label Current.Twist.Row.Label.Diagonal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : NonGaussian.Bridge.Graph I E} {q : I → ℝ} {D B F : Finset α} {P : α → I} {i : α}
    {x y : I} {K g b : ℝ}

def fee (K : ℝ) :=
  ((16*K)^2)^2 * (32*K*foldCost K) * (16*(2*K)^2 + 2*K)

theorem fee_pos (hk : 1 ≤ K) : 0 < fee K := by
  have := zero_lt_one.trans_le hk
  have := foldCost_pos hk
  unfold fee
  positivity

theorem pair_product (h : Diagonal.Local G q D P B K g b)
    (hf : F ⊆ D) (hs : (D.card:ℝ) ≤ 2*F.card) (x y : I) :
    product G q x y F P ^ 2 ≤ average G F P x y q *
      ((16*(2*K)^2 + 2*K) * g * response G q x y) := by
  have hk := h.pos
  have hg := h.positive
  have hn : 0 < (F.card:ℝ) := by linarith only [h.card_pos,hs]
  have hu (u) (hu : u ∈ F) :
      (∑ j ∈ F, response G q (P j) (P u)) ≤ 2*K*g*F.card := by
    exact (h.col (h.inside (hf hu)) (hf.trans h.inside)).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hk.le) hg.le).trans_eq
        (by ring))
  have hp := product_connect G hg (by positivity : 0 < 2*K*g*F.card) F P
    (h.injective.mono (hf.trans h.inside)) (fun u hv => h.full _ (h.inside (hf hv)))
    (fun u hv v hw => h.lower _ (h.inside (hf hv)) _ (h.inside (hf hw))) hu x y
  rw [mul_div_cancel_right₀ _ hn.ne'] at hp
  have hw : window G q F P ≤ 2*K*g := by
    rw [window,inv_mul_eq_div,div_le_iff₀ (by positivity),Finset.sum_comm]
    exact (Finset.sum_le_sum hu).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]; ring)
  have ht : product G q x y F P ≤ 16*(2*K)^2*g*response G q x y := by
    apply le_of_mul_le_mul_left _ hg
    exact hp.trans_eq (by ring)
  exact (product_sq G q x y F P).trans
    (mul_le_mul_of_nonneg_left
      ((add_le_add ht (mul_le_mul_of_nonneg_left hw (response_nonneg ..))).trans_eq (by ring))
      (average_nonneg ..))

theorem product_point (h : Diagonal.Local G q D P B K g b) (hi : i ∈ D) (x y : I) :
    product G q x y D P ^ 2 * b ≤
      fee K * g^2 * response G q x y * four G x y (P i) (P i) q := by
  have hk := h.pos
  have hb := h.double
  have hg := h.positive
  have hc := foldCost_pos h.one
  have hm := four_nonneg G x y (P i) (P i) q
  have hx := response_nonneg G q x y
  rcases (response_nonneg G q y (P i)).eq_or_lt with hy | hy
  · have hz := h.external (h.inside hi) h.inside y
    rw [← hy,mul_zero] at hz
    have he := le_antisymm hz (Finset.sum_nonneg fun _ _ => response_nonneg ..)
    rw [product_eq,he,zero_div,mul_zero,zero_pow (by decide),zero_mul]
    have := fee_pos h.one
    positivity
  obtain ⟨F,hf,hs,ht⟩ := many h hi hy x
  have hn : 0 < (F.card:ℝ) := by linarith only [h.card_pos,hs]
  have hu : average G F P x y q * b ≤ 32*K*foldCost K * g * four G x y (P i) (P i) q := by
    rw [average,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    unfold pairs at ht
    refine ht.trans ?_
    have he := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.card_pos.le hs 2)
          (by positivity : 0 ≤ 8*K*foldCost K)) hg.le) hm
    exact he.trans_eq (by ring)
  have hv := pair_product h hf hs x y
  calc
    _ ≤ ((16*K)^2 * product G q x y F P)^2 * b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (product_nonneg ..)
        (product_compare h hf hs x y) 2) hb.le
    _ ≤ (((16*K)^2)^2 * (average G F P x y q *
        ((16*(2*K)^2 + 2*K) * g * response G q x y))) * b := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) hb.le
    _ = (((16*K)^2)^2 * ((16*(2*K)^2 + 2*K) * g * response G q x y)) *
        (average G F P x y q * b) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (by positivity :
      0 ≤ ((16*K)^2)^2 * ((16*(2*K)^2 + 2*K) * g * response G q x y))).trans_eq
        (by unfold fee; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Point
end
