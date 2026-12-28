module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Factor

/-! # Transferring separated pin bounds to weak insertions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

variable [IsFiniteMeasure ν]

private theorem average_aux (h : Bounds ν H Hπ C) {f : Ω → ℝ} (hf : Bounded f)
    (hall : ∀ I ⊆ W, (∫ ω, f ω * ∏ i ∈ I, H i ω ∂ν) ≤
      D * ∫ ω, ∏ i ∈ I, H i ω ∂ν) (hp : ∀ i ∈ V, 0 ≤ p i)
    (hs : V ⊆ W) (hs' : J ⊆ W) (hd : Disjoint J V) :
    (∫ ω, f ω * factor H J V p ω ∂ν) ≤ D * ∫ ω, factor H J V p ω ∂ν := by
  induction V using Finset.induction_on generalizing J with
  | empty => simpa only [factor, Finset.prod_empty, mul_one] using hall J hs'
  | @insert i V hi ih =>
    obtain ⟨hiJ, hd⟩ := Finset.disjoint_insert_right.mp hd
    have hp' (j : Site) (hj : j ∈ V) := hp j (Finset.mem_insert_of_mem hj)
    have hsV := (Finset.subset_insert i V).trans hs
    have hsJ := Finset.insert_subset (hs (Finset.mem_insert_self i V)) hs'
    have h₁ := ih hp' hsV hs' hd
    have h₂ := ih hp' hsV hsJ (Finset.disjoint_insert_left.mpr ⟨hi, hd⟩)
    rw [h.insert_factor hi hiJ p hf, h.insert_mean hi hiJ p]
    refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (hp i (Finset.mem_insert_self _ _)))).trans_eq ?_
    ring

/-- The same constant works for arbitrary nonnegative weak insertions in
the two regions, with no error depending on the number of pins. -/
theorem Separated.factor_le (hs : Separated ν H V W D) (h : Bounds ν H Hπ C)
    (hp : ∀ i ∈ V, 0 ≤ p i) (hr : ∀ i ∈ W, 0 ≤ r i) :
    (∫ ω, factor H ∅ V p ω * factor H ∅ W r ω ∂ν) ≤
      D * (∫ ω, factor H ∅ V p ω ∂ν) * (∫ ω, factor H ∅ W r ω ∂ν) := by
  refine average_aux h (h.factor_bounded _ _ _) ?_ hr (Finset.Subset.refl _)
    (Finset.empty_subset _) (by simp)
  intro J hJ
  have h₁ (I : Finset Site) (hI : I ⊆ V) :
      (∫ ω, (∏ j ∈ J, H j ω) * ∏ i ∈ I, H i ω ∂ν) ≤
        D * (∫ ω, ∏ j ∈ J, H j ω ∂ν) * (∫ ω, ∏ i ∈ I, H i ω ∂ν) := by
    simpa only [mul_comm, mul_left_comm, mul_assoc] using hs.joint_le I hI J hJ
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    average_aux h (Bounded.prod J h.bounded) h₁ hp (Finset.Subset.refl _)
      (Finset.empty_subset _) (by simp)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
