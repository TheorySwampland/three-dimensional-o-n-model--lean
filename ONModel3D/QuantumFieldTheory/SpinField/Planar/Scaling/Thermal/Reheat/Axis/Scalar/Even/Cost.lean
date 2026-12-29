module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four pair costs need only hold on the two words being paired.
Erasing the two marked occurrences preserves these local bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even

open Collision Stable
open Collision.Group.Word (Bound loss)
open Collision.Removal (mark mark_map)
open Crossing.Unitarity.Word (price)

variable {I J : Type} {F : Data (I ⊕ J)} {C t : ℝ}
    {p n : List I} {a b : List J}

structure PairBound (F : Data (I ⊕ J)) (C t : ℝ) (p n : List I) (a b : List J) : Prop where
  inside : ∀ i ∈ p, ∀ j ∈ n, (F [.inl i] [.inl j]).re ≤ C
  outside : ∀ i ∈ a, ∀ j ∈ b, (F [.inr i] [.inr j]).re ≤ C
  forward : ∀ i ∈ p, ∀ j ∈ b, (F [.inl i] [.inr j]).re ≤ C*t
  backward : ∀ i ∈ a, ∀ j ∈ n, (F [.inr i] [.inl j]).re ≤ C*t

theorem surplus (hf : Result F) (hp : PairBound F C t p n a b)
    (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1) {k : ℕ} (hn : n.length = p.length + k) :
    (F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr)).re ≤
      price C (p.length+a.length) * t^k := by
  let r : I ⊕ J → ℝ := Sum.elim (fun _ => C/t) (fun _ => C)
  let s : I ⊕ J → ℝ := Sum.elim (fun _ => t) (fun _ => 1)
  have hr : 0 ≤ r := by rintro (i|j); exact div_nonneg hc ht.le; exact hc
  have hs : 0 ≤ s := by rintro (i|j); exact ht.le; exact zero_le_one
  have hb : ∀ x ∈ p.map Sum.inl ++ a.map Sum.inr, ∀ y ∈ n.map Sum.inl ++ b.map Sum.inr,
      (F [x] [y]).re ≤ r x * s y := by
    intro x hx y hy
    simp only [List.mem_append, List.mem_map] at hx hy
    rcases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;> rcases hy with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact (hp.inside i hi j hj).trans_eq (div_mul_cancel₀ C ht.ne').symm
    · have hl := mul_le_of_le_one_right hc hu
      exact (hp.forward i hi j hj).trans (hl.trans (((le_div_iff₀ ht).mpr hl).trans_eq (mul_one _).symm))
    · exact hp.backward i hi j hj
    · exact (hp.outside i hi j hj).trans_eq (mul_one C).symm
  rw [← hf.norm_eq]
  refine (hf.weighted_bound _ _ r s hr hs hb).trans_eq ?_
  simp only [price, List.length_append, List.length_map, List.map_append, List.map_map,
    Function.comp_def, r, s, Sum.elim_inl, Sum.elim_inr, List.map_const', List.prod_append,
    List.prod_replicate, one_pow, mul_one, hn, pow_add, div_pow]
  field_simp

private theorem loss_le (hf : Result F) (hp : PairBound F C t p n a b)
    (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1) (he : n.length = p.length) :
    loss F (p.map Sum.inl) (n.map Sum.inl) (a.map Sum.inr) (b.map Sum.inr) ≤
      p.length * b.length * C * price C (p.length-1+a.length) * t^2 := by
  simp only [loss, mark_map]
  unfold mark
  let M := C * price C (p.length-1+a.length) * t^2
  refine (Finset.sum_le_card_nsmul _ _ ((Finset.univ (α := Fin b.length)).card • M) fun i _ =>
    Finset.sum_le_card_nsmul _ _ M fun j _ => ?_).trans_eq ?_
  · have hn : n.length = (p.eraseIdx i.val).length + 1 := by
      rw [List.length_eraseIdx_of_lt i.isLt, he]
      have := i.isLt
      omega
    have hp' : PairBound F C t (p.eraseIdx i.val) n a (b.eraseIdx j.val) :=
      ⟨fun i hi j hj => hp.inside i (List.eraseIdx_subset hi) j hj,
        fun i hi j hj => hp.outside i hi j (List.eraseIdx_subset hj),
        fun i hi j hj => hp.forward i (List.eraseIdx_subset hi) j (List.eraseIdx_subset hj),
        hp.backward⟩
    have hw := surplus hf hp' hc ht hu hn
    rw [List.length_eraseIdx_of_lt i.isLt, pow_one] at hw
    refine (mul_le_mul (hp.forward _ (List.get_mem p i) _ (List.get_mem b j))
      hw (hf.nonneg _ _) (mul_nonneg hc ht.le)).trans_eq ?_
    unfold M
    ring
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M
    ring

theorem connected (hf : Result F) (hp : PairBound F C t p n a b) (hp' : PairBound F C t p n b a)
    (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1) (he : n.length = p.length) (he' : a.length = b.length)
    (hb : Bound F (p.map Sum.inl) (n.map Sum.inl) (a.map Sum.inr) (b.map Sum.inr)) :
    |(F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr)).re -
      (F (p.map Sum.inl) (n.map Sum.inl)).re * (F (a.map Sum.inr) (b.map Sum.inr)).re| ≤
      p.length * b.length * C * price C (p.length-1+a.length) * t^2 := by
  refine abs_le.mpr ⟨?_, (sub_le_iff_le_add'.mpr hb.upper).trans (loss_le hf hp hc ht hu he)⟩
  have h := (sub_le_iff_le_add'.mpr hb.lower).trans (loss_le hf hp' hc ht hu he)
  rw [← he'] at h ⊢
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Even
