module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Riesz
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Ordered magnetic words define a contraction by their reflected Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier

open Filter Set
open scoped Topology InnerProductSpace

variable {E H ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X : ι → E} {Y : ι → H}

def sector (X : ι → E) := (Submodule.span ℂ (range X)).topologicalClosure

theorem base (X : ι → E) (i : ι) : X i ∈ sector X :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i,rfl⟩)

theorem approximate {x : E} (hx : x ∈ sector X) :
    ∃ c : ℕ → ι →₀ ℂ, Tendsto (fun n => Finsupp.linearCombination ℂ X (c n)) atTop (𝓝 x) := by
  rw [sector,← Finsupp.range_linearCombination ℂ (v := X)] at hx
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hx
  choose c hc using hu
  exact ⟨c,ht.congr fun n => (hc n).symm⟩

/-- The vacuum norm is dominated by the field norm because reflection is an isometry. -/
theorem span_bound {U : E →ₗᵢ[ℂ] E}
    (h : ∀ i j, ⟪Y i,Y j⟫_ℂ = ⟪U (X i),X j⟫_ℂ) (c : ι →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ Y c‖ ≤ ‖Finsupp.linearCombination ℂ X c‖ := by
  let x := Finsupp.linearCombination ℂ X c
  let y := Finsupp.linearCombination ℂ Y c
  have hp : ⟪y,y⟫_ℂ = ⟪U x,x⟫_ℂ := by
    simp only [x,y,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,
      sum_inner,inner_sum,inner_smul_left,inner_smul_right,h]
  have hle := norm_inner_le_norm (𝕜 := ℂ) (U x) x
  rw [← hp,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),U.norm_map,← sq] at hle
  exact le_of_sq_le_sq hle (norm_nonneg _)

variable [CompleteSpace E] [CompleteSpace H]

/-- Extend the observed words by continuity on their closed span and by zero on its orthogonal. -/
theorem extend {U : E →ₗᵢ[ℂ] E}
    (h : ∀ i j, ⟪Y i,Y j⟫_ℂ = ⟪U (X i),X j⟫_ℂ) :
    ∃ J : E →L[ℂ] H, ‖J‖ ≤ 1 ∧ ∀ i, J (X i) = Y i := by
  let g := Finsupp.linearCombination ℂ X
  let F := Finsupp.linearCombination ℂ Y
  let W := (LinearMap.range g).topologicalClosure
  let : CompleteSpace W := (LinearMap.range g).isClosed_topologicalClosure.completeSpace_coe
  let e := g.codRestrict W fun c => (LinearMap.range g).le_topologicalClosure
    (LinearMap.mem_range_self g c)
  have hd : DenseRange e := by
    intro x
    apply closure_subtype.mpr
    rw [← Set.range_comp]
    exact x.property
  have hn (c : ι →₀ ℂ) : ‖F c‖ ≤ 1 * ‖e c‖ := by
    rw [one_mul]
    exact span_bound h c
  let A := F.extendOfNorm e
  refine ⟨A.comp W.orthogonalProjectionOnto,?_,fun i => ?_⟩
  · exact (ContinuousLinearMap.opNorm_comp_le ..).trans
      ((mul_le_of_le_one_right (norm_nonneg _) W.orthogonalProjectionOnto_norm_le).trans
        (LinearMap.opNorm_extendOfNorm_le hd zero_le_one hn))
  let c : ι →₀ ℂ := Finsupp.single i 1
  have he : (e c).val = X i := by
    change g c = X i
    simp only [g,c,Finsupp.linearCombination_single,one_smul]
  rw [← he,ContinuousLinearMap.comp_apply,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    show A (e c) = F c from LinearMap.extendOfNorm_eq hd ⟨1,hn⟩ c]
  simp only [F,c,Finsupp.linearCombination_single,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Ambient.Carrier
end
