module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Lift

/-! An isometric representation of a total family is fixed by the
matrix of all its scalar products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology

open Finsupp (linearCombination)

variable {I E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem dense_family {x : I → H}
    (ht : ∀ u : H, (∀ i, ⟪u,x i⟫_ℝ = 0) → u = 0) :
    DenseRange (linearCombination ℝ x) := by
  let V := linearCombination ℝ x
  change Dense (V.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Submodule.mem_bot]
  refine ht z fun i => ?_
  rw [real_inner_comm]
  exact hz (x i) ⟨Finsupp.single i 1,by simp [V]⟩

theorem transport (x : I → H) (y : I → E)
    (ht : ∀ u : H, (∀ i, ⟪u,x i⟫_ℝ = 0) → u = 0)
    (he : ∀ i j, ⟪y i,y j⟫_ℝ = ⟪x i,x j⟫_ℝ) :
    ∃ R : H →ₗᵢ[ℝ] E, ∀ i, R (x i) = y i := by
  let V := linearCombination ℝ x
  let W := linearCombination ℝ y
  have hn (p : I →₀ ℝ) : ‖W p‖ = ‖V p‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
    simp only [V,W,Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,he]
  have hd : DenseRange V := dense_family ht
  let L := W.extendOfNorm V
  have hL (p : I →₀ ℝ) : L (V p) = W p :=
    LinearMap.extendOfNorm_eq hd ⟨1,fun q => by rw [one_mul,hn]⟩ p
  have h (z : H) : ‖L z‖ = ‖z‖ := by
    refine hd.induction_on (p := fun v => ‖L v‖ = ‖v‖) z
      (isClosed_eq L.continuous.norm continuous_norm) fun p => ?_
    rw [hL,hn]
  refine ⟨⟨L.toLinearMap,h⟩,fun i => ?_⟩
  change L (x i) = y i
  simpa only [V,W,Finsupp.linearCombination_single,one_smul] using hL (Finsupp.single i 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
