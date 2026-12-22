module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes

/-! Extend the orthogonal-axis comparison to products of independently
weighted spins. The site chosen at any position is unrestricted by the
choices at the other positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing

open Critical MeasureTheory

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n m : ℕ} {ι : Type}
  {S : Finset Site}

theorem weighted_nonneg (hp : HasPositiveSpinMoments ν)
    (l : Fin n → Fin 2) {c : Fin n → Site → ℝ} (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) :
    0 ≤ ∫ σ, ∏ i, weightedSpin S (c i) σ (l i) ∂ν.toMeasure := by
  rw [integral_product_weightedSpin ν S l c]
  exact Finset.sum_nonneg fun z _ =>
    mul_nonneg (Finset.prod_nonneg fun i _ => hc i _ (z i).property) (hp _ _ _)

theorem weighted_opposite (ho : OppositeAxes ν 0 1)
    {c : Fin n → Site → ℝ} {d : Fin m → Site → ℝ}
    (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) (hd : ∀ j, ∀ x ∈ S, 0 ≤ d j x) :
    (∫ σ, (∏ i, weightedSpin S (c i) σ 0) * (∏ j, weightedSpin S (d j) σ 1) ∂ν.toMeasure) ≤
      (∫ σ, ∏ i, weightedSpin S (c i) σ 0 ∂ν.toMeasure) *
      (∫ σ, ∏ j, weightedSpin S (d j) σ 1 ∂ν.toMeasure) := by
  let l := Fin.append (fun _ : Fin n => (0 : Fin (2 : ℕ+))) (fun _ : Fin m => (1 : Fin (2 : ℕ+)))
  have he (σ : SpinConfiguration 2) :
      (∏ k, weightedSpin S (Fin.append c d k) σ (l k)) =
      (∏ i, weightedSpin S (c i) σ 0) * ∏ j, weightedSpin S (d j) σ 1 := by
    simp only [l,Fin.prod_univ_add,Fin.append_left,Fin.append_right]
  simp_rw [← he]
  rw [integral_product_weightedSpin,integral_product_weightedSpin,integral_product_weightedSpin,
    Finset.sum_mul_sum,← (Fin.appendEquiv (α := ↥S) n m).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
  change (∏ k, Fin.append c d k (Fin.append z w k).val) *
    spinMoment ν l (fun k => (Fin.append z w k).val) ≤ _
  have hz : (fun k => (Fin.append z w k).val) =
      Fin.append (fun i => (z i).val) (fun j => (w j).val) := by
    funext k
    cases k using Fin.addCases <;> simp
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,hz]
  have h₁ := Finset.prod_nonneg (s := Finset.univ) fun i _ => hc i _ (z i).property
  have h₂ := Finset.prod_nonneg (s := Finset.univ) fun j _ => hd j _ (w j).property
  exact (mul_le_mul_of_nonneg_left (ho n m (fun i => (z i).val) (fun j => (w j).val))
    (mul_nonneg h₁ h₂)).trans_eq (mul_mul_mul_comm _ _ _ _)

/-- Enumerate selected slots without identifying coincident spins. -/
theorem prod_slots (s : Finset ι) (f : ι → ℝ) :
    ∏ k ∈ s, f k = ∏ j : Fin s.card, f (s.equivFin.symm j) := by
  rw [← Finset.prod_coe_sort]
  exact (Fintype.prod_equiv s.equivFin.symm _ _ (fun _ => rfl)).symm

theorem weighted_subword_nonneg (hp : HasPositiveSpinMoments ν) (s : Finset ι) (a : Fin 2)
    {c : ι → Site → ℝ} (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) :
    0 ≤ ∫ σ, ∏ k ∈ s, weightedSpin S (c k) σ a ∂ν.toMeasure := by
  simp_rw [prod_slots s]
  exact weighted_nonneg hp (fun _ => a) (c := fun j => c (s.equivFin.symm j))
    (fun j => hc _)

theorem weighted_subword_opposite (ho : OppositeAxes ν 0 1) (s t : Finset ι)
    {c : ι → Site → ℝ} (hc : ∀ i, ∀ x ∈ S, 0 ≤ c i x) :
    (∫ σ, (∏ i ∈ s, weightedSpin S (c i) σ 0) * (∏ j ∈ t, weightedSpin S (c j) σ 1)
      ∂ν.toMeasure) ≤
      (∫ σ, ∏ i ∈ s, weightedSpin S (c i) σ 0 ∂ν.toMeasure) *
      (∫ σ, ∏ j ∈ t, weightedSpin S (c j) σ 1 ∂ν.toMeasure) := by
  simp_rw [prod_slots s,prod_slots t]
  exact weighted_opposite ho (c := fun i => c (s.equivFin.symm i))
    (d := fun j => c (t.equivFin.symm j)) (fun _ => hc _) (fun _ => hc _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing
end
