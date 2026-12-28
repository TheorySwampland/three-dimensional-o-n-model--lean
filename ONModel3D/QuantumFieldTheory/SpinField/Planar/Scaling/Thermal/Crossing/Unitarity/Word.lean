module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Stable.Separate.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Limit

/-! Decay across two groups of magnetic labels. A negative surplus
of k labels in the inner group costs k powers of the crossed pair.
In the neutral covariance one explicit crossing leaves a unit surplus
of the opposite sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word

open Collision Stable
open Collision.Group.Word (Bound loss)
open Collision.Removal (mark mark_map)

variable {I J : Type} {F : Data (I ⊕ J)} {C t : ℝ}

structure PairBound (F : Data (I ⊕ J)) (C t : ℝ) : Prop where
  inside : ∀ i j, (F [.inl i] [.inl j]).re ≤ C
  outside : ∀ i j, (F [.inr i] [.inr j]).re ≤ C
  forward : ∀ i j, (F [.inl i] [.inr j]).re ≤ C*t
  backward : ∀ i j, (F [.inr i] [.inl j]).re ≤ C*t

def price (C : ℝ) (m : ℕ) : ℝ := m.factorial * C^m

/-- Weight a positive inner label by `C/t` and a negative one by `t`.
The weights of each internal pair multiply to `C`. -/
theorem surplus (hf : Result F) (hp : PairBound F C t) (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1)
    (p n : List I) (a b : List J) {k : ℕ} (he : n.length = p.length + k) :
    (F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr)).re ≤
      price C (p.length+a.length) * t^k := by
  let r : I ⊕ J → ℝ := Sum.elim (fun _ => C/t) (fun _ => C)
  let s : I ⊕ J → ℝ := Sum.elim (fun _ => t) (fun _ => 1)
  have hr : 0 ≤ r := by rintro (i|j); exact div_nonneg hc ht.le; exact hc
  have hs : 0 ≤ s := by rintro (i|j); exact ht.le; exact zero_le_one
  have hb (x y : I ⊕ J) : (F [x] [y]).re ≤ r x * s y := by
    rcases x with i|i <;> rcases y with j|j
    · exact (hp.inside i j).trans_eq (div_mul_cancel₀ C ht.ne').symm
    · have hl := mul_le_of_le_one_right hc hu
      exact (hp.forward i j).trans (hl.trans (((le_div_iff₀ ht).mpr hl).trans_eq (mul_one _).symm))
    · exact hp.backward i j
    · exact (hp.outside i j).trans_eq (mul_one C).symm
  rw [← hf.norm_eq]
  refine (hf.weighted_bound _ _ r s hr hs (fun i _ j _ => hb i j)).trans_eq ?_
  simp only [price, List.length_append, List.length_map, List.map_append, List.map_map,
    Function.comp_def, r, s, Sum.elim_inl, Sum.elim_inr, List.map_const', List.prod_append,
    List.prod_replicate, one_pow, mul_one, he, pow_add, div_pow]
  field_simp

/-- After marking the positive inner and negative outer labels, the
remaining inner word has exactly one excess negative occurrence. -/
theorem loss_le (hf : Result F) (hp : PairBound F C t) (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1)
    (p n : List I) (a b : List J) (he : n.length = p.length) :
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
    have hw := surplus hf hp hc ht hu (p.eraseIdx i.val) n a (b.eraseIdx j.val) hn
    rw [List.length_eraseIdx_of_lt i.isLt, pow_one] at hw
    refine (mul_le_mul (hp.forward _ _) hw (hf.nonneg _ _) (mul_nonneg hc ht.le)).trans_eq ?_
    unfold M
    ring
  · simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold M
    ring

/-- Centering the neutral word costs two crossed pairs. Repeated
locations are allowed on both sides. -/
theorem connected (hf : Result F) (hp : PairBound F C t) (hc : 0 ≤ C) (ht : 0 < t) (hu : t ≤ 1)
    (p n : List I) (a b : List J) (he : n.length = p.length)
    (hb : Bound F (p.map Sum.inl) (n.map Sum.inl) (a.map Sum.inr) (b.map Sum.inr)) :
    (F (p.map Sum.inl ++ a.map Sum.inr) (n.map Sum.inl ++ b.map Sum.inr)).re -
        (F (p.map Sum.inl) (n.map Sum.inl)).re * (F (a.map Sum.inr) (b.map Sum.inr)).re ≤
      p.length * b.length * C * price C (p.length-1+a.length) * t^2 :=
  (sub_le_iff_le_add'.mpr hb.upper).trans (loss_le hf hp hc ht hu p n a b he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Unitarity.Word
