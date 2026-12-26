module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Definition

/-! With the other sites fixed, each possible conflict of the first
sample has the same upper bound. The tail can contain repetitions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

variable {I : Type} (R : I → I → Prop) [DecidableRel R] {w : I →₀ ℝ} {δ : ℝ}

private theorem head_conflict (hw : Prob w)
    (h : ∀ y, sum w (fun x => if R x y then 0 else 1) ≤ δ) (p : List I) :
    sum w (fun x => if ∀ y ∈ p, R x y then 0 else 1) ≤ (p.length : ℝ) * δ := by
  induction p with
  | nil => simp [sum]
  | cons y p ih =>
    have he (x : I) :
        (if ∀ z ∈ y :: p, R x z then (0:ℝ) else 1) ≤
          (if R x y then 0 else 1) + (if ∀ z ∈ p, R x z then 0 else 1) := by
      simp only [List.forall_mem_cons]
      split_ifs <;> norm_num
      tauto
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    refine le_trans ?_ (add_le_add (h y) ih)
    unfold sum
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (he x) (hw.1 x)

/-- Condition on the tail. If it already fails the pairwise test, use
the trivial bound of one. Otherwise only the new conflicts remain. -/
theorem separation_head (hw : Prob w) (hδ : 0 ≤ δ)
    (h : ∀ y, sum w (fun x => if R x y then 0 else 1) ≤ δ) (p : List I) :
    sum w (fun x => if (x :: p).Pairwise R then 0 else 1) ≤
      (if p.Pairwise R then 0 else 1) + (p.length : ℝ) * δ := by
  by_cases hp : p.Pairwise R
  · simpa only [List.pairwise_cons,hp,and_true,ite_true,zero_add] using head_conflict R hw h p
  · simp only [List.pairwise_cons,hp,and_false,ite_false,hw.2]
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
