module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Screen.Definition

/-! Apply the bare row estimate to the chain with a prescribed final
weight. The supersolution pays twice the cost of that terminal row.
In particular, a cost of one half gives a full chain bound of one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain

open NonGaussian.Bridge

variable {I E : Type} [Fintype I] [Fintype E] {g : Graph I E}
  {r : I → ℝ} {J : I → I → ℝ}

/-- A terminal insertion can carry a different weight from every
internal step. Sum that insertion out before comparing the chain. -/
theorem Bound.row (h : Bound g r J) (hr : 0 ≤ r) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (hR : Row g r a (1/2)) {w : I → ℝ} (hw : 0 ≤ w) {c : ℝ} (hc : 0 ≤ c)
    (hW : Row g w a c) (i : I) :
    ∑ j, J i j * w j * a j ≤ 2*c*a i := by
  let D (x : I) := ∑ j, J x j * w j * a j
  have step (x : I) : D x ≤ c*a x + ∑ k, response g 1 x k * r k * D k := by
    refine (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.step x j) (hw j)) (ha j).le).trans ?_
    simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul]
    refine add_le_add (hW x) (le_of_eq ?_)
    rw [Finset.sum_comm]
    simp only [D,Finset.mul_sum,mul_assoc]
  refine le_supersolution (next := fun _ j => j) (K := fun x k => response g 1 x k * r k)
    (A := fun x => c*a x) (D := D) (U := fun x => 2*c*a x)
    (fun _ k => mul_nonneg (response_nonneg g _ _ _) (hr k)) ha
    (fun x => (hR x).trans_lt (by linarith only [ha x])) step ?_ i
  intro x
  have he : ∑ k, response g 1 x k * r k * (2*c*a k) =
      2*c * ∑ k, response g 1 x k * r k * a k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left (hR x) (by positivity : 0 ≤ 2*c)]

theorem Bound.full (h : Bound g r J) (hr : 0 ≤ r) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (hR : Row g r a (1/2)) (i : I) :
    ∑ j, J i j * r j * a j ≤ a i := by
  simpa only [show (2:ℝ) * (1/2) = 1 by norm_num,one_mul] using
    h.row hr ha hR hr (by norm_num) hR i

theorem Bound.full_column (h : Bound g r J) (hr : 0 ≤ r) {a : I → ℝ} (ha : ∀ i, 0 < a i)
    (hR : Row g r a (1/2)) (j : I) :
    ∑ k, r k * a k * J k j ≤ a j := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (h.full hr ha hR j)
  rw [h.symm k j,mul_comm _ (J j k),mul_assoc]

theorem Scale.swap {a b : I → ℝ} (h : Scale g r a b) : Scale g r b a :=
  ⟨h.hb,h.ha,h.minus,h.plus⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Chain
