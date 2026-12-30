module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Telescope products in a coefficient seminorm. Each factor is
charged according to its own length. A change costs a single small
parameter across the whole signed family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open WordJet Finset
open scoped Classical

variable {R : Type*} [CommRing R] {N : RingSeminorm R} {δ K V : ℝ}
    {α β : Type} {P : Program α β} {n : ℕ} {c : ℝ →+* R}
    {f g : Slot α β → R}

theorem change {I : Type*} {s : Finset I} {p q : I → R} {w : I → ℝ}
    (hN : N 1 ≤ 1) (hd : 0 ≤ δ)
    (h : ∀ i ∈ s, N (p i) ≤ w i ∧ N (q i) ≤ w i ∧ N (p i - q i) ≤ δ * w i) :
    N ((∏ i ∈ s, p i) - ∏ i ∈ s, q i) ≤ δ * ∏ i ∈ s, (2*w i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert i s hi ih =>
    have hx := h i (mem_insert_self _ _)
    have hs (j : I) (hj : j ∈ s) := h j (mem_insert_of_mem hj)
    have hq := WordJet.prod_le hN s q (B := fun j => 2*w j) fun j hj => by
      have h₀ := (hs j hj).2.1
      exact h₀.trans (by linarith only [(apply_nonneg N (q j)).trans h₀])
    have h₀ := (apply_nonneg N (p i)).trans hx.1
    have h₁ := (map_mul_le_mul N _ _).trans
      (mul_le_mul hx.1 (ih hs) (apply_nonneg _ _) h₀)
    have h₂ := (map_mul_le_mul N _ _).trans
      (mul_le_mul hx.2.2 hq (apply_nonneg _ _) (mul_nonneg hd h₀))
    rw [prod_insert hi,prod_insert hi,prod_insert hi]
    rw [show p i * (∏ j ∈ s, p j) - q i * (∏ j ∈ s, q j) =
      p i * ((∏ j ∈ s, p j) - ∏ j ∈ s, q j) + (p i-q i) * (∏ j ∈ s, q j) by ring]
    exact (map_add_le_add N _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

namespace Program

theorem finish_eq_sum (P : Program α β) (c : ℝ →+* R) (f : Slot α β → R) :
    P.finish c f = ∑ i, c (P.weight i) * ∏ j, f (P.item i j) := by
  unfold finish
  refine sum_congr rfl fun i _ => ?_
  rw [P.product i f,factors,Multiset.map_cons,Multiset.prod_cons,mul_assoc]

theorem sum_bound (h : P.Budget n V) (hc : ∀ x, N (c x) = |x|)
    {w : P.I → R} (hK : 0 ≤ K) (hb : ∀ i, N (w i) ≤ K) :
    N (∑ i, c (P.weight i) * w i) ≤ V * K := by
  refine (map_sum_le_sum N _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h.signed hK))
  rw [variation,sum_mul]
  refine sum_le_sum fun i _ => ?_
  exact (map_mul_le_mul N _ _).trans (mul_le_mul (hc _).le (hb i) (apply_nonneg _ _) (abs_nonneg _))

theorem finish_bound (h : P.Budget n V) (hc : ∀ x, N (c x) = |x|) (hK : 1 ≤ K)
    (hf : ∀ i, ∀ t ∈ P.factors i, N (f t) ≤ K ^ length t) :
    N (P.finish c f) ≤ V * K^(n+1) := by
  rw [finish_eq_sum]
  have hn : N 1 ≤ 1 := by simpa only [map_one,abs_one] using (hc 1).le
  refine sum_bound h hc (pow_nonneg (zero_le_one.trans hK) _) fun i => ?_
  refine (WordJet.prod_le hn univ (fun j => f (P.item i j))
    (B := fun j => K ^ length (P.item i j)) fun j _ => hf i _ (P.item_mem i j)).trans ?_
  rw [prod_pow_eq_pow_sum,size_eq]
  exact pow_le_pow_right₀ hK (Nat.succ_le_succ (h.count i))

theorem finish_change (h : P.Budget n V) (hc : ∀ x, N (c x) = |x|) (hK : 1 ≤ K)
    (hd : 0 ≤ δ)
    (hf : ∀ i, ∀ t ∈ P.factors i, N (f t) ≤ K ^ length t ∧ N (g t) ≤ K ^ length t ∧
      N (f t - g t) ≤ δ * K ^ length t) :
    N (P.finish c f - P.finish c g) ≤ V * (δ * (2*K)^(n+1)) := by
  rw [finish_eq_sum,finish_eq_sum,← sum_sub_distrib]
  simp only [← mul_sub]
  have hn : N 1 ≤ 1 := by simpa only [map_one,abs_one] using (hc 1).le
  have hk : 1 ≤ 2*K := one_le_mul_of_one_le_of_one_le (by norm_num) hK
  refine sum_bound h hc (mul_nonneg hd (pow_nonneg (zero_le_one.trans hk) _)) fun i => ?_
  have he := change (s := univ) (p := fun j => f (P.item i j)) (q := fun j => g (P.item i j))
    (w := fun j => K ^ length (P.item i j)) hn hd fun j _ => hf i _ (P.item_mem i j)
  refine he.trans (mul_le_mul_of_nonneg_left (le_trans (b := ∏ j, (2*K) ^ length (P.item i j)) ?_ ?_) hd)
  · refine prod_le_prod₀ (g := fun j => (2*K) ^ length (P.item i j))
      (fun _ _ => mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans hK) _)) fun j _ => ?_
    have hp : 1 ≤ length (P.item i j) := by
      cases P.item i j <;> simp [length]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (Nat.ne_of_gt hp))
      (pow_nonneg (zero_le_one.trans hK) _)
  · rw [prod_pow_eq_pow_sum,size_eq]
    exact pow_le_pow_right₀ hk (Nat.succ_le_succ (h.count i))

end Program

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
