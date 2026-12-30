module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Removal
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Strict approximation in operator norm persists after replacing each reference vector by a nearby admissible test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open InnerProductSpace (rankOne rankOne_apply)
open scoped Topology InnerProductSpace

variable {E P : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {T : E →L[ℝ] E} {u : P → E} {q : ℝ} {S : P → Prop}

theorem expansion_continuous (w : Fin m → ℝ) :
    Continuous fun z : Fin m → E => expansion z w := by
  have hu (z : Fin m → E) : expansion z w = ∑ i, w i • rankOne ℝ (z i) (z i) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [expansion_apply,_root_.sum_apply]
    simp only [_root_.smul_apply,rankOne_apply,smul_smul]
  simp only [hu]
  refine continuous_finsetSum _ fun i _ => ?_
  have hf : Continuous fun z : Fin m → E => (rankOne ℝ (z i) : E →L[ℝ] E →L[ℝ] E) :=
    (rankOne ℝ).continuous.comp (continuous_apply i)
  exact (hf.clm_apply (continuous_apply i)).const_smul (w i)

theorem removal_of_closure {a : Fin m → E} {w : Fin m → ℝ}
    (ht : ‖T-expansion a w‖ < q) (ha : ∀ j, a j ∈ closure (u '' {p | S p})) :
    Removal T u q S := by
  have hc : Continuous fun z : Fin m → E => ‖T-expansion z w‖ :=
    (continuous_const.sub (expansion_continuous w)).norm
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((hc.tendsto a).eventually (gt_mem_nhds ht))
  have h (j) : ∃ p, S p ∧ ‖u p-a j‖ ≤ δ/2 := by
    obtain ⟨_,⟨p,hp,rfl⟩,h'⟩ := Metric.mem_closure_iff.mp (ha j) (δ/2) (half_pos hδ)
    rw [dist_comm,dist_eq_norm_sub] at h'
    exact ⟨p,hp,h'.le⟩
  choose x hs hx using h
  refine ⟨m,x,w,hs,hd (show u ∘ x ∈ Metric.ball a δ from ?_)⟩
  rw [Metric.mem_ball,dist_eq_norm_sub]
  exact ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr hx).trans_lt (half_lt_self hδ)

omit [InnerProductSpace ℝ E] in
theorem image_of_focus (hu : DenseRange u) {F : E → E} (hc : Continuous F)
    (f : P → P) (hf : ∀ p, F (u p) = u (f p)) (hs : ∀ p, S (f p))
    {a : E} (ha : F a = a) : a ∈ closure (u '' {p | S p}) := by
  have he : F '' Set.range u ⊆ u '' {p | S p} := by
    rintro _ ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨f p,hs p,(hf p).symm⟩
  exact closure_mono he (image_closure_subset_closure_image hc ⟨a,hu a,ha⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
