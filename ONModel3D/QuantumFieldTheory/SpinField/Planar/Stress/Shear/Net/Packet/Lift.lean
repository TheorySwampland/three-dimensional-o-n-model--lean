module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! The reflected family is an isometry in ordinary L². The cross
Gram formula then contracts its magnetic radial image. This argument
also transfers all exterior tests at once to the closed linear span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet

open Filter
open scoped Topology RealInnerProductSpace

variable {ι H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pair_span {f g : ι → H} {F G : ι → E}
    (h : ∀ i j, ⟪f i,g j⟫ = ⟪F i,G j⟫) (p : ι →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ f p,Finsupp.linearCombination ℝ g p⟫ =
      ⟪Finsupp.linearCombination ℝ F p,Finsupp.linearCombination ℝ G p⟫ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, h]

variable {f g : ι → H} {V : ι → E}

theorem contract (hi : ∀ i j, ⟪g i,g j⟫ = ⟪f i,f j⟫)
    (hc : ∀ i j, ⟪V i,V j⟫ = ⟪f i,g j⟫) (p : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ V p‖ ≤ ‖Finsupp.linearCombination ℝ f p‖ := by
  have he := pair_span hi p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  have hs := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, pair_span hc p, sq]
  exact (real_inner_le_norm (Finsupp.linearCombination ℝ f p)
    (Finsupp.linearCombination ℝ g p)).trans_eq (by rw [hs])

/-- Simultaneous representation against every compatible exterior
observable and state pair. -/
def Admits (f : ι → H) (V : ι → E) (P : H) : Prop :=
  ∃ v : E, ‖v‖ ≤ ‖P‖ ∧ ∀ (q : H) (w : E),
    (∀ i, ⟪f i,q⟫ = ⟪V i,w⟫) → ⟪P,q⟫ = ⟪v,w⟫

theorem admits [CompleteSpace E] (hi : ∀ i j, ⟪g i,g j⟫ = ⟪f i,f j⟫)
    (hc : ∀ i j, ⟪V i,V j⟫ = ⟪f i,g j⟫) {P : H}
    (hP : P ∈ (Submodule.span ℝ (Set.range f)).topologicalClosure) : Admits f V P := by
  rw [← Finsupp.range_linearCombination] at hP
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show P ∈ closure (Set.range (Finsupp.linearCombination ℝ f)) from hP)
  choose p hp using hu
  have hT : Tendsto (fun n => Finsupp.linearCombination ℝ f (p n)) atTop (𝓝 P) := by
    simpa only [hp] using ht
  let W := fun n => Finsupp.linearCombination ℝ V (p n)
  have hW : CauchySeq W := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
      (cauchySeq_iff_tendsto_dist_atTop_0.mp hT.cauchySeq)
    dsimp only [W]
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    exact contract hi hc _
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete hW
  refine ⟨v, le_of_tendsto_of_tendsto hv.norm hT.norm
    (Eventually.of_forall fun n => contract hi hc _), fun q w hw => ?_⟩
  refine tendsto_nhds_unique (hT.inner tendsto_const_nhds) ?_
  refine (hv.inner (tendsto_const_nhds (x := w))).congr fun n => ?_
  simp only [W, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
    real_inner_smul_left, hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Packet
end
