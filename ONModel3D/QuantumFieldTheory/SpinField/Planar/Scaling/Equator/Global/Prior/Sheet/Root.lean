module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Discount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The endpoint weights of a sparse record sum to order r³. The sum
over distances is taken by parts against the count of nearby sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Finset StatisticalMechanics
open Window.Bridge
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Position (sum_rpow_le)

variable {S U V : Finset Site} {Q : ℝ} {c : Site} {r : ℕ}

/-- Summation by parts for a decreasing function of a positive integer
label with at most A·l labels up to l. -/
theorem layers {d : Site → ℕ} {g : ℕ → ℝ} {A : ℝ} (hd : ∀ x ∈ V, 1 ≤ d x)
    (hn : ∀ l, 1 ≤ l → ((V.filter fun x => d x ≤ l).card : ℝ) ≤ A * l) (hg : Antitone g)
    (r : ℕ) :
    (∑ x ∈ V with d x ≤ r, g (d x)) + (A * r - (V.filter fun x => d x ≤ r).card) * g r ≤
      A * ∑ j ∈ range r, g (j+1) := by
  have h0 : (V.filter fun x => d x ≤ 0) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx h => by have := hd x hx; omega
  induction r with
  | zero => simp only [h0]; simp
  | succ r ih =>
    let N (l : ℕ) := V.filter fun x => d x ≤ l
    let E := V.filter fun x => d x = r+1
    have hu : N (r+1) = N r ∪ E := by
      ext x
      simp only [N,E,mem_filter,mem_union]
      constructor
      · rintro ⟨h,h'⟩
        rcases Nat.lt_or_ge r (d x) with h''|h''
        · exact Or.inr ⟨h,by omega⟩
        exact Or.inl ⟨h,h''⟩
      rintro (⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨h,by omega⟩
      exact ⟨h,by omega⟩
    have he : Disjoint (N r) E := disjoint_left.mpr fun x hx hy => by
      have h := (mem_filter.mp hx).2
      have h' := (mem_filter.mp hy).2
      omega
    have hs : (∑ x ∈ N (r+1), g (d x)) = (∑ x ∈ N r, g (d x)) + E.card * g (r+1) := by
      rw [hu,sum_union he,add_right_inj]
      rw [sum_congr rfl fun x hx => congrArg g (mem_filter.mp hx).2,sum_const,nsmul_eq_mul]
    have hc : ((N (r+1)).card : ℝ) = (N r).card + E.card := by
      rw [hu,card_union_of_disjoint he,Nat.cast_add]
    have hp : 0 ≤ A * r - (N r).card := by
      rcases Nat.eq_zero_or_pos r with h|h
      · subst h
        simp [N,h0]
      exact sub_nonneg.mpr (hn r h)
    have hm := mul_le_mul_of_nonneg_left (hg (Nat.le_succ r)) hp
    change (∑ x ∈ N (r+1), g (d x)) + (A * (r+1:ℕ) - (N (r+1)).card) * g (r+1) ≤ _
    change (∑ x ∈ N r, g (d x)) + (A * r - (N r).card) * g r ≤ _ at ih
    rw [hs,hc,sum_range_succ,mul_add]
    push_cast
    linarith only [ih,hm]

private def tail (r l : ℕ) : ℝ := ((r:ℝ) / max 1 (l:ℝ))^(13/14:ℝ)

private theorem tail_anti (r : ℕ) : Antitone (tail r) := fun a b h =>
  Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    (by positivity) (max_le_max le_rfl (Nat.cast_le.mpr h))) (by norm_num)

private theorem tail_sum (hr : 1 ≤ r) : (∑ j ∈ range r, tail r (j+1)) ≤ 14 * r := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  have he (j : ℕ) : tail r (j+1) = (r:ℝ)^(13/14:ℝ) * ((j:ℝ)+1)^(-(13/14:ℝ)) := by
    have hj : (0:ℝ) < (j:ℝ)+1 := by positivity
    rw [tail,Nat.cast_add,Nat.cast_one,max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) j]),
      Real.div_rpow hp.le hj.le,Real.rpow_neg hj.le,div_eq_mul_inv]
  simp_rw [he]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (sum_rpow_le (α := 13/14) (by norm_num) (by norm_num) r) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,← Real.rpow_add hp]
  norm_num
  ring

theorem root_sum (h : Thin S Q) (hr : 1 ≤ r) (hv : V ⊆ move c (box (2*r))) :
    (∑ x ∈ V, root r S x ^ 13) ≤ (125 + 4500 * Q) * (r:ℝ)^3 := by
  classical
  let W := V.filter fun x => x ∉ S ∧ radius r S x < r
  have hw : W ⊆ V := filter_subset _ _
  have hpos (x) (hx : x ∈ W) : 1 ≤ radius r S x := radius_pos hr (mem_filter.mp hx).2.1
  have hn (l : ℕ) (hl : 1 ≤ l) :
      ((W.filter fun x => radius r S x ≤ l).card : ℝ) ≤ Q * (r:ℝ)^2 * l := by
    refine h c r l hr hl _ ((filter_subset _ _).trans (hw.trans hv)) fun x hx => ?_
    obtain ⟨hx,hd⟩ := mem_filter.mp hx
    obtain ⟨_,hs,hlt⟩ := mem_filter.mp hx
    refine ⟨hs,?_⟩
    have hm : radius r S x ∈ distances r S x := min'_mem _ _
    rcases mem_insert.mp hm with he|he
    · omega
    obtain ⟨y,hy,he⟩ := mem_image.mp he
    exact ⟨y,hy,by rw [← displacement,he]; exact_mod_cast hd⟩
  have hf : (W.filter fun x => radius r S x ≤ r) = W :=
    filter_true_of_mem fun x _ => radius_le r S x
  have hs := layers hpos hn (tail_anti r) r
  rw [hf] at hs
  have hz : 0 ≤ (Q * (r:ℝ)^2 * r - W.card) * tail r r := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (Real.rpow_nonneg (by positivity) _)
    simpa only [hf] using hn r hr
  have hq : 0 ≤ Q * (r:ℝ)^2 := mul_nonneg h.nonneg (sq_nonneg _)
  have ht := (mul_le_mul_of_nonneg_left (tail_sum hr) hq)
  have h₁ : (∑ x ∈ W, root r S x ^ 13) = ∑ x ∈ W, tail r (radius r S x) :=
    sum_congr rfl fun x hx => by
      rw [root_face hr,ratio,ite_eq_right (mem_filter.mp hx).2.1,tail]
  have h₂ : (∑ x ∈ V \ W, root r S x ^ 13) ≤ V.card := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun x hx => ?_).trans ?_
    · obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
      rw [root_face hr,ratio]
      split
      · exact (Real.one_rpow _).le
      rename_i hs
      have he : radius r S x = r := by
        have := radius_le r S x
        by_contra hne
        exact hn (mem_filter.mpr ⟨hx,hs,by omega⟩)
      have h1 : (1:ℝ) ≤ r := by exact_mod_cast hr
      rw [he,max_eq_right h1,div_self (by positivity),Real.one_rpow]
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_card sdiff_subset)
  have h₃ := site_count hr hv
  rw [← sum_sdiff hw,h₁]
  have h₄ : 0 ≤ Q * (r:ℝ)^3 := mul_nonneg h.nonneg (by positivity)
  linarith only [hs,hz,ht,h₂,h₃,h₄]

theorem risk_sum {H : ℝ} (h : Thin S Q) (hr : 1 ≤ r) (hh : 1 ≤ H)
    (hu : U ⊆ move c (box (2*r))) (hv : V ⊆ move c (box (2*r))) (F : Site → Site → ℝ) :
    (∑ x ∈ U, ∑ y ∈ V, risk r S H F x y) ≤ H^25 * (∑ x ∈ U, ∑ y ∈ V, F x y)
      + 2 * ((125 + 4500 * Q) * (r:ℝ)^3)^2 / H := by
  let W := fun x => root r S x ^ 13
  let B := (125 + 4500 * Q) * (r:ℝ)^3
  have hw (x) : 0 ≤ W x := pow_nonneg (zero_le_one.trans (root_one hr _ _)) _
  have hz : 0 ≤ B := (sum_nonneg (s := U) fun x _ => hw x).trans (root_sum h hr hu)
  have hm : (∑ x ∈ U, W x) * (∑ y ∈ V, W y) ≤ B^2 := by
    rw [sq]
    exact mul_le_mul (root_sum h hr hu) (root_sum h hr hv) (sum_nonneg fun y _ => hw y) hz
  simp only [risk,sum_add_distrib,← mul_sum,← sum_div,mul_pow]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (zero_le_one.trans hh))
  rw [sum_mul] at hm
  simpa only [W,B,mul_pow,mul_sum] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
