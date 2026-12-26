module

public import ONModel3D.StatisticalMechanics.Susceptibility.Disjoint.Independence

/-! Factor the twisted and untwisted partition functions for a sum of
tables supported on disjoint sets of angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint

open MeasureTheory PhaseDiagram FixedCenter.Large.Plane

variable {V I L : Type} [Fintype V] [Fintype I] [Fintype L]
  (q : L → XY.Charge V) (A : I → L → ℝ) (b : L → ℝ)

omit [Fintype V] in
theorem weight_prod (z : V → Circle) :
    tableWeight q (fun l => ∑ x, A x l) b z = ∏ x, tableWeight q (A x) b z := by
  simp only [tableWeight, Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Complex.exp_sum]

variable [DecidableEq V] (S : I → Finset V)
  (hd : ∀ x y, x ≠ y → _root_.Disjoint (S x) (S y))
  (hl : ∀ x l, A x l ≠ 0 → ∀ z w, (∀ v ∈ S x, z v = w v) → q l z = q l w)

include hl in
omit [DecidableEq V] [Fintype V] [Fintype I] in
theorem weight_local (x : I) : Local (S x) (tableWeight q (A x) b) := by
  intro z w hz
  refine congrArg Complex.exp (Finset.sum_congr rfl fun l _ => ?_)
  by_cases h : A x l = 0
  · simp [h]
  · rw [shifted, shifted, hl x l h z w hz]

include hd hl

theorem partition_prod :
    tablePartition q (fun l => ∑ x, A x l) b = ∏ x, tablePartition q (A x) b := by
  simp only [tablePartition, weight_prod]
  exact integral_factor S _ hd (fun _ => continuous_tableWeight _ _ _)
    (weight_local q A b S hl) Finset.univ

theorem zero_prod :
    XY.partition q (fun l => ∑ x, A x l) 1 = ∏ x, XY.partition q (A x) 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod]
  simpa only [tablePartition_zero] using partition_prod q A 0 S hd hl

theorem ratio_prod (hA : ∀ x l, 0 ≤ A x l) :
    (tablePartition q (fun l => ∑ x, A x l) b).re / XY.partition q (fun l => ∑ x, A x l) 1 =
      ∏ x, (tablePartition q (A x) b).re / XY.partition q (A x) 1 := by
  have hr (x : I) : tablePartition q (A x) b = ((tablePartition q (A x) b).re : ℂ) := by
    apply Complex.ext
    · simp
    · rw [tablePartition_im q (hA x), Complex.ofReal_im]
  rw [partition_prod q A b S hd hl, zero_prod q A S hd hl, Finset.prod_div_distrib]
  have hc := Finset.prod_congr (s₁ := Finset.univ) rfl (fun x _ => hr x)
  rw [hc, ← Complex.ofReal_prod, Complex.ofReal_re]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Disjoint
end
