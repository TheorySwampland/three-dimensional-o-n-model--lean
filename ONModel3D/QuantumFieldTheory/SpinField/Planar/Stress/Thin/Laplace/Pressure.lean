module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Insert

/-! # A quadratic upper bound for the pressure of positive insertions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

variable [IsProbabilityMeasure ν]

private theorem factor_bound_aux (h : Bounds ν H Hπ C) (hp : ∀ i ∈ W, 0 ≤ p i)
    (hs : V ⊆ W) :
    (∫ ω, factor H ∅ V p ω ∂ν) ≤
      Real.exp (∑ i ∈ V, p i * (1 + C^2 * ∑ j ∈ W, p j * (1 + ‖i-j‖)⁻¹)) := by
  induction V using Finset.induction_on with
  | empty => simp [factor]
  | @insert i V hi ih =>
    have hs' : V ⊆ W := (Finset.subset_insert i V).trans hs
    have hp' (j : Site) (hj : j ∈ V) := hp j (hs' hj)
    have hpi := hp i (hs (Finset.mem_insert_self _ _))
    let F := ∫ ω, factor H ∅ V p ω ∂ν
    let a := 1 + C^2 * ∑ j ∈ W, p j * (1 + ‖i-j‖)⁻¹
    have hf : 0 ≤ F := integral_nonneg (h.factor_nonneg ∅ hp')
    have hu : (∫ ω, H i ω * factor H ∅ V p ω ∂ν) ≤ a * F := by
      refine (h.insert_weak hp' (by simp : Disjoint (∅ : Finset Site) V) (Finset.notMem_empty _) hi).trans ?_
      simp only [Finset.sum_empty, mul_zero, add_zero]
      refine mul_le_mul_of_nonneg_right (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hs'
          (fun j hj _ => mul_nonneg (hp j hj) (by positivity))) (sq_nonneg C))) hf
    rw [h.insert_mean hi (Finset.notMem_empty _) p, Finset.sum_insert hi, Real.exp_add]
    simp only [factor_hard (Finset.notMem_empty i)]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu hpi)).trans ?_
    change F + p i * (a * F) ≤ Real.exp (p i * a) * _
    rw [show F + p i * (a * F) = (p i * a + 1) * F by ring]
    exact mul_le_mul (Real.add_one_le_exp _) (ih hs') hf (Real.exp_pos _).le

theorem Bounds.factor_bound (h : Bounds ν H Hπ C) (hp : ∀ i ∈ V, 0 ≤ p i) :
    (∫ ω, factor H ∅ V p ω ∂ν) ≤ Real.exp ((∑ i ∈ V, p i) +
      C^2 * ∑ i ∈ V, ∑ j ∈ V, p i * p j * (1 + ‖i-j‖)⁻¹) := by
  refine (factor_bound_aux h hp (Finset.Subset.refl _)).trans_eq ?_
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_add, mul_one, mul_left_comm (p i)]
  simp only [Finset.mul_sum, mul_assoc]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
