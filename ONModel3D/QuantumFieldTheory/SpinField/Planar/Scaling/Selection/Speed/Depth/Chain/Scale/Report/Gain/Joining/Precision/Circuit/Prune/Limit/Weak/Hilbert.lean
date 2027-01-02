module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-! Extract one subsequence for every test vector. Only the closed span of the given
sequence needs to be separable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Filter TopologicalSpace
open InnerProductSpace (toDual)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {u : ℕ → E} {C : ℝ}

private theorem weak_in_span [SeparableSpace E] (h : ∀ᶠ n in atTop, ‖u n‖ ≤ C) :
    ∃ z : E, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ y : E, Tendsto (fun n => inner ℝ (u (f n)) y) atTop (𝓝 (inner ℝ z y)) := by
  let d : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (toDual ℝ E (u n))
  have hd : ∀ᶠ n in atTop, d n ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C := by
    filter_upwards [h] with n hn
    change dist (toDual ℝ E (u n)) 0 ≤ C
    rw [dist_zero_right,LinearIsometryEquiv.norm_map]
    exact hn
  obtain ⟨a,_,f,hf,ht⟩ := (WeakDual.isSeqCompact_closedBall ℝ E 0 C).subseq_of_frequently_in
    (x := d) hd.frequently
  obtain ⟨z,hz⟩ := (toDual ℝ E).surjective (WeakDual.toStrongDual a)
  refine ⟨z,f,hf,fun y => ?_⟩
  have hp := ((WeakDual.eval_continuous (𝕜 := ℝ) y).tendsto a).comp ht
  change Tendsto (fun n => inner ℝ (u (f n)) y) atTop (𝓝 (WeakDual.toStrongDual a y)) at hp
  rw [← hz] at hp
  exact hp

theorem weak_hilbert (h : ∀ᶠ n in atTop, ‖u n‖ ≤ C) :
    ∃ z : E, ∃ f : ℕ → ℕ, StrictMono f ∧
      ∀ y : E, Tendsto (fun n => inner ℝ (u (f n)) y) atTop (𝓝 (inner ℝ z y)) := by
  let S := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have hs : IsSeparable (S : Set E) := (Set.countable_range u).isSeparable.span.closure
  let : SeparableSpace S := hs.separableSpace
  let : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
  let v : ℕ → S := fun n => ⟨u n,Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_range_self n))⟩
  obtain ⟨z,f,hf,ht⟩ := weak_in_span (u := v) (C := C) h
  refine ⟨z,f,hf,fun y => ?_⟩
  have hv := ht (S.orthogonalProjectionOnto y)
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
