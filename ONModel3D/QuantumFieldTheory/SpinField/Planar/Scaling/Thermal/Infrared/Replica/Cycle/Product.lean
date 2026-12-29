module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle.Pair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Each spatial coordinate has its own finite test, weight and
pairing choice. Factoring the four independent index sums lets the
direct terms appear only where that choice permits them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {I : κ → Type*} [∀ k, Fintype (I k)]
    {w : ∀ k, I k → ℝ} {G H : ∀ k, I k → I k → ℝ} {A B D : κ → ℝ}

private theorem split_product (f : ∀ k, I k → I k → I k → I k → ℝ) :
    (∑ a : ∀ k, I k, ∑ b : ∀ k, I k, ∑ c : ∀ k, I k, ∑ d : ∀ k, I k,
      ∏ k, f k (a k) (b k) (c k) (d k)) = ∏ k, ∑ i, ∑ j, ∑ l, ∑ m, f k i j l m := by
  rw [Fintype.prod_sum (fun k i => ∑ j, ∑ l, ∑ m, f k i j l m)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.prod_sum (fun k j => ∑ l, ∑ m, f k (a k) j l m)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum (fun k l => ∑ m, f k (a k) (b k) l m)]
  refine Finset.sum_congr rfl fun c _ => ?_
  exact (Fintype.prod_sum (fun k m => f k (a k) (b k) (c k) m)).symm

theorem product (s : κ → Bool) (hw : ∀ k i, 0 ≤ w k i) (hw' : ∀ k, (∑ i, w k i) ≤ 1)
    (hg : ∀ k, Row (w k) (G k) (A k)) (hh : ∀ k, Row (w k) (H k) (B k))
    (hk : ∀ k, s k = true → Row (w k) (fun a b => G k a b * H k a b) (D k)) :
    (∑ a : ∀ k, I k, ∑ b : ∀ k, I k, ∑ c : ∀ k, I k, ∑ d : ∀ k, I k, ∏ k,
      w k (a k)*w k (b k)*w k (c k)*w k (d k)*G k (a k) (b k)*G k (c k) (d k) *
        ((if s k then H k (a k) (b k)*H k (c k) (d k) else 0) +
          H k (a k) (c k)*H k (b k) (d k) + H k (a k) (d k)*H k (b k) (c k))) ≤
        ∏ k, ((if s k then (D k)^2 else 0) + 2*(A k)^2*(B k)^2) := by
  rw [split_product (I := I) (fun k a b c d =>
    w k a*w k b*w k c*w k d*G k a b*G k c d *
      ((if s k then H k a b * H k c d else 0) + H k a c*H k b d + H k a d*H k b c))]
  apply Finset.prod_le_prod₀
  · intro k _
    refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ => ?_
    have h₁ := hw k a
    have h₂ := hw k b
    have h₃ := hw k c
    have h₄ := hw k d
    have hx (i j : I k) := ((hg k).entry i j).1
    have hy (i j : I k) := ((hh k).entry i j).1
    refine mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg h₁ h₂) h₃) h₄) (hx a b)) (hx c d))
      (add_nonneg (add_nonneg ?_ (mul_nonneg (hy a c) (hy b d))) (mul_nonneg (hy a d) (hy b c)))
    split
    · exact mul_nonneg (hy a b) (hy c d)
    exact le_rfl
  intro k _
  cases hs : s k with
  | false => simpa only [Bool.false_eq_true,ite_false,zero_add] using pair (hw k) (hw' k) (hg k) (hh k)
  | true => simpa only [ite_true] using triple (hw k) (hw' k) (hg k) (hh k) (hk k hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Cycle
end
