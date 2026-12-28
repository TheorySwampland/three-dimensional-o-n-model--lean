module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Sum

/-! Combining the detached cumulant bounds and the estimate for the
still grouped residual projection. All constants are charged per label
of the completed partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {R : ℕ}
  {g : I → I} {q : Choice I} {C D a Y : ℝ}
  {x : I → LatticeBond} {r : I → ℝ} {F : Finset I → ℝ}

theorem paste (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h : ∀ A ∈ q.2.parts, ∃ u : Tree I, u.Fits A ∧
      |F A| ≤ C^A.card * branch R a x r u A)
    (hy : ∃ v : Finset I → Tree I, (∀ A ∈ leftover g q.1, (v A).Fits A) ∧
      |Y| ≤ ∏ A ∈ leftover g q.1, D^A.card * branch R a x r (v A) A) :
    ∃ t : Finset I → Tree I, Covers (complete g q) t ∧
      |(∏ A ∈ q.2.parts, F A) * Y| ≤
        (max C D)^Fintype.card I *
          ∏ A ∈ (complete g q).parts, branch R a x r (t A) A := by
  choose! u hu hb using h
  obtain ⟨v,hv,hy⟩ := hy
  let t := fun A => if A ∈ q.2.parts then u A else v A
  let W := fun A : Finset I => (max C D)^A.card * branch R a x r (t A) A
  have ht₁ (A) (ha : A ∈ q.2.parts) : t A = u A := ite_eq_left ha
  have ht₂ (A) (ha : A ∈ leftover g q.1) : t A = v A :=
    ite_eq_right fun h => disjoint_left.mp (disjoint_leftover g q) h ha
  have hf : |∏ A ∈ q.2.parts, F A| ≤ ∏ A ∈ q.2.parts, W A := by
    rw [abs_prod]
    refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A hA => (hb A hA).trans ?_
    unfold W
    rw [ht₁ A hA]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC (le_max_left ..) _)
      (branch_pos ..).le
  have hy' : |Y| ≤ ∏ A ∈ leftover g q.1, W A := by
    refine hy.trans (prod_le_prod₀ (fun A _ => mul_nonneg (pow_nonneg hD _)
      (branch_pos ..).le) fun A hA => ?_)
    unfold W
    rw [ht₂ A hA]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hD (le_max_right ..) _)
      (branch_pos ..).le
  refine ⟨t,?_,?_⟩
  · intro A hA
    rcases mem_union.mp (show A ∈ q.2.parts ∪ leftover g q.1 from hA) with hA | hA
    · rw [ht₁ _ hA]
      exact hu _ hA
    · rw [ht₂ _ hA]
      exact hv _ hA
  · rw [abs_mul]
    refine (mul_le_mul hf hy' (abs_nonneg _) ((abs_nonneg _).trans hf)).trans_eq ?_
    rw [← prod_union (disjoint_leftover g q), ← complete_parts]
    simp only [W,prod_mul_distrib,prod_pow_eq_pow_sum,(complete g q).sum_card_parts,card_univ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
