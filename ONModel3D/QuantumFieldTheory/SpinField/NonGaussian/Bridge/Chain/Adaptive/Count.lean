module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Price

/-! A price which uses at most two coordinates of a tuple leaves all other coordinates free. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

variable {α : Type*}

/-- The sum over all tuples of one coordinate. -/
theorem sum_one (B : Finset α) (p : α → ℝ) (m : ℕ) (i : Fin (m+1)) :
    ∑ t : Fin (m+1) → ↥B, p (t i).val = (B.card:ℝ)^m * ∑ x ∈ B, p x := by
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+1) => ↥B) i),Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [← Finset.mul_sum,Finset.sum_subtype B (fun _ => Iff.rfl) p]

/-- The sum over all tuples of two different coordinates. -/
theorem sum_two (B : Finset α) (p : α → α → ℝ) (m : ℕ) {i j : Fin (m+2)} (h : j ≠ i) :
    ∑ t : Fin (m+2) → ↥B, p (t i).val (t j).val = (B.card:ℝ)^m * ∑ x ∈ B, ∑ y ∈ B, p x y := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ : Fin (m+2) => ↥B) i),Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [Finset.sum_congr rfl fun (x : ↥B) _ => sum_one B (p x.val) m k,← Finset.mul_sum,
    Finset.sum_subtype B (fun _ => Iff.rfl) fun x => ∑ y ∈ B, p x y]

/-- The sum over all tuples and all ordered pairs of coordinates. -/
theorem sum_pairs (B : Finset α) (p : α → α → ℝ) (m : ℕ) :
    ∑ t : Fin (m+2) → ↥B, ∑ i, ∑ j ∈ Finset.univ.erase i, p (t i).val (t j).val =
      ((m:ℝ)+2) * ((m:ℝ)+1) * (B.card:ℝ)^m * ∑ x ∈ B, ∑ y ∈ B, p x y := by
  rw [Finset.sum_comm]
  have he (i : Fin (m+2)) : ∑ t : Fin (m+2) → ↥B, ∑ j ∈ Finset.univ.erase i, p (t i).val (t j).val =
      ((m:ℝ)+1) * ((B.card:ℝ)^m * ∑ x ∈ B, ∑ y ∈ B, p x y) := by
    rw [Finset.sum_comm,Finset.sum_congr rfl fun j hj => sum_two B p m (Finset.ne_of_mem_erase hj),
      Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
