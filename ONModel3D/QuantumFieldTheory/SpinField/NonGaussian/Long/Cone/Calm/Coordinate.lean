module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Young

/-! Tuples with a condition on one or two coordinates. With one coordinate in a
set the sum of the products is the weight of the set times the free coordinates;
with a coordinate close to another one it is at most the largest weight of a
neighbourhood times the free coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm

open scoped ENNReal

variable {I : Type} [Fintype I] {n : ℕ}

theorem sum_insert (F : (Fin (n+1) → I) → ℝ≥0∞) (p : Fin (n+1)) :
    ∑ t, F t = ∑ y, ∑ t' : Fin n → I, F (p.insertNth y t') := by
  rw [← (Fin.insertNthEquiv (fun _ => I) p).sum_comp,Fintype.sum_prod_type]
  rfl

theorem sum_power (a : I → ℝ≥0∞) : ∑ t' : Fin n → I, ∏ i, a (t' i) = (∑ x, a x)^n := by
  rw [← Fin.prod_const,Finset.prod_univ_sum (fun _ => Finset.univ) (fun _ => a),Fintype.piFinset_univ]

omit [Fintype I] in
theorem prod_insert (a : I → ℝ≥0∞) (p : Fin (n+1)) (y : I) (t' : Fin n → I) :
    ∏ l, a (Fin.insertNth (α := fun _ => I) p y t' l) = a y * ∏ i, a (t' i) := by
  rw [Fin.prod_univ_succAbove _ p,Fin.insertNth_apply_same]
  simp only [Fin.insertNth_apply_succAbove]

/-- Tuples with one coordinate in a set. -/
theorem sum_one_coord (a : I → ℝ≥0∞) (U : I → Prop) [DecidablePred U] (p : Fin (n+1)) :
    ∑ t : Fin (n+1) → I, (if U (t p) then ∏ l, a (t l) else 0) =
      (∑ x, if U x then a x else 0) * (∑ x, a x)^n := by
  rw [sum_insert _ p,Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.insertNth_apply_same,prod_insert a p y]
  split_ifs
  · rw [← sum_power,Finset.mul_sum]
  · simp

/-- Tuples with one coordinate close to another one. -/
theorem sum_pair_coord (a : I → ℝ≥0∞) (R : I → I → Prop) [DecidableRel R] {p q : Fin (n+1)}
    (h : q ≠ p) {B : ℝ≥0∞} (hB : ∀ x, (∑ y, if R x y then a y else 0) ≤ B) :
    ∑ t : Fin (n+1) → I, (if R (t q) (t p) then ∏ l, a (t l) else 0) ≤ B * (∑ x, a x)^n := by
  obtain ⟨z,hz⟩ := Fin.exists_succAbove_eq h
  rw [sum_insert _ p,Finset.sum_comm,← sum_power,Finset.mul_sum]
  refine Finset.sum_le_sum fun t' _ => ?_
  have he (y : I) : (if R (Fin.insertNth (α := fun _ => I) p y t' q)
      (Fin.insertNth (α := fun _ => I) p y t' p) then
      ∏ l, a (Fin.insertNth (α := fun _ => I) p y t' l) else 0) = (∏ i, a (t' i)) * (if R (t' z) y then a y else 0) := by
    rw [← hz,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same,prod_insert a p y]
    split_ifs
    · ring
    · simp
  simp only [he,← Finset.mul_sum]
  rw [mul_comm B]
  exact mul_le_mul' le_rfl (hB _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm
end
