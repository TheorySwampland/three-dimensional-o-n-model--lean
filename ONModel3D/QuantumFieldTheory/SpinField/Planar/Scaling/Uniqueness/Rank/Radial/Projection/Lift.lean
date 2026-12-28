module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Span

/-!
# Lifting a finite band by the original preparations

A fixed finite list provides a linear right inverse to band projection.
It corrects the band coordinates of any sufficiently close approximation
without enlarging the family of preparations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

theorem Separates.closed_span [CompleteSpace E] (h : Separates C u)
    (hc : IsClosed (C : Set E)) (hu : ∀ i, u i ∈ C) :
    (span ℝ (range u)).topologicalClosure = C := by
  let V := (span ℝ (range u)).topologicalClosure
  have hle : V ≤ C := topologicalClosure_minimal _
    (span_le.mpr (range_subset_iff.mpr hu)) hc
  refine le_antisymm hle fun x hx => ?_
  have hp := V.starProjection_apply_mem x
  have hz : x - V.starProjection x = 0 := by
    refine h _ (C.sub_mem hx (hle hp)) fun i => ?_
    exact V.sub_starProjection_mem_orthogonal x _ (le_topologicalClosure _
      (subset_span (mem_range_self i)))
  exact (sub_eq_zero.mp hz).symm ▸ hp

variable [FiniteDimensional ℝ W]

theorem Separates.lift (h : Separates C u) (hle : W ≤ C) :
    ∃ L : W →L[ℝ] E, (∀ x, W.orthogonalProjectionOnto (L x) = x) ∧
      ∀ x, L x ∈ span ℝ (range u) := by
  obtain ⟨a,b,hb⟩ := h.basis hle
  let L := b.constr ℝ (u ∘ a)
  have he : W.orthogonalProjectionOnto.toLinearMap.comp L = LinearMap.id := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,show L (b i) = u (a i) from b.constr_basis ℝ _ i,
      LinearMap.id_apply,hb]
    rfl
  have hs : LinearMap.range L ≤ span ℝ (range u) := by
    rw [show L = b.constr ℝ (u ∘ a) from rfl,b.constr_range]
    exact span_mono (Set.range_comp_subset_range _ _)
  exact ⟨L.toContinuousLinearMap,fun x => LinearMap.congr_fun he x,fun x => hs ⟨x,rfl⟩⟩

def combine (u : I → E) (c : I →₀ ℝ) : E := c.sum fun i a => a • u i

theorem combine_mem (hu : ∀ i, u i ∈ C) (c : I →₀ ℝ) : combine u c ∈ C :=
  C.sum_mem fun i _ => C.smul_mem _ (hu i)

theorem Separates.approximate [CompleteSpace E] (h : Separates C u)
    (hc : IsClosed (C : Set E)) (hu : ∀ i, u i ∈ C) (hle : W ≤ C)
    (x : W) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : I →₀ ℝ, W.orthogonalProjectionOnto (combine u c) = x ∧
      ‖combine u c - x.val‖ < ε := by
  obtain ⟨L,hL,hf⟩ := h.lift hle
  let correct := fun y => y + L (x - W.orthogonalProjectionOnto y)
  have hd : Continuous correct := by unfold correct; fun_prop
  have hz : correct x.val = x.val := by
    unfold correct
    rw [W.orthogonalProjectionOnto_mem_subspace_eq_self,
      sub_self,map_zero,add_zero]
  have he : ∀ᶠ y in 𝓝 x.val, ‖correct y - x.val‖ < ε :=
    ((hd.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (by simpa only [Pi.sub_apply,hz,sub_self,norm_zero] using hε)))
  have hm : x.val ∈ closure (↑(span ℝ (range u)) : Set E) := by
    change x.val ∈ (span ℝ (range u)).topologicalClosure
    rw [h.closed_span hc hu]
    exact hle x.property
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hm _ he
  have hmem : correct y ∈ span ℝ (range u) := Submodule.add_mem _ hy' (hf _)
  obtain ⟨c,hc'⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  change combine u c = correct y at hc'
  refine ⟨c,?_,hc'.symm ▸ hy⟩
  rw [hc']
  unfold correct
  rw [map_add,hL,add_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
