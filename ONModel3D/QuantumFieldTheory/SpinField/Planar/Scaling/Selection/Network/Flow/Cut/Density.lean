module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Orbit
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! A fixed radial power sends a dense class to a total class modulo the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {s : Set E}

theorem Symmetric.pow (hs : Symmetric T) (m : ℕ) : Symmetric (T^m) := by
  intro x y
  have h := hs.pair m 0 x y
  rw [pow_zero,Nat.add_zero] at h
  exact h

theorem Symmetric.kernel (hs : Symmetric T) (m : ℕ) {x : E} (hx : (T^m) x = 0) :
    T x = 0 := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero] at hx
    change x = 0 at hx
    rw [hx,map_zero]
  | succ m ih =>
    rw [pow_succ] at hx
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [hs,ih (x := T x) hx,inner_zero_right]

omit [InnerProductSpace ℝ E] in
theorem dense_image {X : Type*} [TopologicalSpace X] {f : E → X}
    (hf : Continuous f) (hs : Dense s) :
    closure (Set.range f) ⊆ closure (f '' s) := by
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x,rfl⟩
  exact image_closure_subset_closure_image hf ⟨x,hs x,rfl⟩

variable [CompleteSpace E]

theorem Symmetric.approximate (ht : Symmetric T) (hs : Dense s) (m : ℕ) (x : E) :
    ∃ w ∈ closure ((T^m) '' s), T (x-w) = 0 := by
  let U := LinearMap.range (T^m).toLinearMap
  obtain ⟨w,hw,hz⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal
    (K := U.topologicalClosure) x
  refine ⟨w,dense_image (T^m).continuous hs hw,ht.kernel m ?_⟩
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← ht.pow m]
  exact Submodule.inner_right_of_mem_orthogonal (U.le_topologicalClosure ⟨_,rfl⟩) hz

theorem Symmetric.dense (ht : Symmetric T) (hs : Dense s) (m : ℕ) :
    Dense {x : E | ∃ y ∈ s, ∃ z : E, T z = 0 ∧ x = (T^m) y + z} := by
  intro x
  obtain ⟨w,hw,hz⟩ := ht.approximate hs m x
  have hc : Continuous fun y : E => y + (x-w) := continuous_id.add continuous_const
  refine closure_mono ?_ (image_closure_subset_closure_image hc
    ⟨w,hw,show w + (x-w) = x by abel⟩)
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨y,hy,x-w,hz,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
