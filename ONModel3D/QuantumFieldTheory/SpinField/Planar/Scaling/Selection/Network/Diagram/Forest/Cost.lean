module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Partition
import Mathlib.Tactic.Ring

/-! Charge the incoming edge of every branch, including the root edges.
The subtree partitions then count each branch and each mark once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest

open Finset QFTInfra.Foundation

variable {s : Shape} {A B : ℝ} {x : Data s}

def length : Branch s → ℕ
  | .inl _ => 0
  | .inr i => s.2.2 i + 1

theorem sum_length (s : Shape) : ∑ i : Branch s, length i = marks s := by
  simp [Fintype.sum_sum_type, length, marks]

theorem card_branch (s : Shape) : Fintype.card (Branch s) = endpoints s := by
  simp [Branch, Leg, Chain, endpoints]

theorem no_child_leg (hA : 1 < A) (hB : A ^ 2 < B) {D : Finset (Branch s)} (i : Leg s) :
    children A B x D (some (.inl i)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  have hj' := child_inside hj
  change radius (center x (first j) - center x (first (.inl i))) + outer A B x j < 0 at hj'
  have ho := (cover_radii hA hB x j).1.trans (cover_radii hA hB x j).2.le
  exact hj'.not_ge (add_nonneg (Real.sqrt_nonneg _) ho)

theorem cost_bound (h : Valid A B x) (hA : 1 < A) (hB : A ^ 2 < B)
    {T C q : ℝ} (hT : 1 ≤ T) (hC : 1 ≤ C) (hq : 0 ≤ q)
    (v : Branch s → ℝ) (hv : ∀ i, 0 ≤ v i)
    (hloc : ∀ i, v i ≤ T * q ^ length i * C ^ (children A B x univ (some i)).card *
      ∏ j ∈ children A B x univ (some i), v j) :
    C ^ (roots A B x univ).card * (∏ i ∈ roots A B x univ, v i) ≤
      (C * T) ^ endpoints s * q ^ marks s := by
  classical
  let D := (univ : Finset (Branch s))
  let K (i : Branch s) := children A B x D (some i)
  let S := subtree A B x D
  let w (i : Branch s) := (C * T) * q ^ length i
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have collect (J : Finset (Branch s)) :
      C ^ J.card * (∏ j ∈ J, v j) = ∏ j ∈ J, C * v j := by
    rw [prod_mul_distrib, prod_const]
  have bound (n : ℕ) : ∀ i : Branch s, (S i).card = n →
      C * v i ≤ ∏ j ∈ S i, w j := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro i hi
      have hChild : (∏ j ∈ K i, C * v j) ≤ ∏ j ∈ K i, ∏ k ∈ S j, w k := by
        refine prod_le_prod₀ (fun j _ => mul_nonneg hC₀ (hv j)) fun j hj => ?_
        exact ih (S j).card ((child_subtree_card_lt hA hB hj).trans_le hi.le) j rfl
      calc
        C * v i ≤ C * (T * q ^ length i * C ^ (K i).card * (∏ j ∈ K i, v j)) :=
          mul_le_mul_of_nonneg_left (hloc i) hC₀
        _ = w i * (∏ j ∈ K i, C * v j) := by
          rw [← collect (K i)]
          dsimp only [w]
          ring
        _ ≤ w i * (∏ j ∈ K i, ∏ k ∈ S j, w k) :=
          mul_le_mul_of_nonneg_left hChild (mul_nonneg (mul_nonneg hC₀ hT₀) (pow_nonneg hq _))
        _ = _ := by
          apply Additive.ofMul.injective
          simpa only [ofMul_mul, ofMul_prod] using
            sum_subtree h hA hB (D := D) (mem_univ i) (fun j => Additive.ofMul (w j))
  calc
    _ = ∏ i ∈ roots A B x D, C * v i := collect _
    _ ≤ ∏ i ∈ roots A B x D, ∏ j ∈ S i, w j :=
      prod_le_prod₀ (fun i _ => mul_nonneg hC₀ (hv i)) (fun i _ => bound _ i rfl)
    _ = ∏ j ∈ D, w j := by
      apply Additive.ofMul.injective
      simpa only [ofMul_prod] using
        sum_roots_subtree h hA hB D (fun j => Additive.ofMul (w j))
    _ = _ := by
      simp only [w, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, D,
        card_univ, card_branch, sum_length, mul_pow]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest
end
