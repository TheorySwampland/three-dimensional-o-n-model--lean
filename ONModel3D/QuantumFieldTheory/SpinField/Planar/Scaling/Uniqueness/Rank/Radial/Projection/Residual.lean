module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Band.Regular

/-!
# Uniform conversion of heat residual into distance

On a common pair of spectral gaps, the norm of the part outside the
selected eigenspace is bounded by its measured heat residual. The
constant is independent of the law in the neighborhood.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open scoped Topology InnerProductSpace

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C W : Submodule ℝ E} {u : I → E}

open Selection.Threshold Selection.Threshold.Transport Module.End

variable {T : E →L[ℝ] E} {D : Set ℝ}

variable {q r L M : ℝ}

theorem residual_bound (hq : q < r) (hr : r < L) (hm : L < M)
    (ht : Cut.Heat T) {v w : E}
    (hw : Cut.Acts T (fun t => cutoff L M t - cutoff q r t) v w) :
    ‖v - w‖ ≤ cost r L M * ‖T v - Real.exp (-L) • v‖ := by
  refine Cut.Acts.norm_le (T := T) (f := ratio q r L M) ?_ ht (cost_pos hr hm).le
    (fun t _ => ratio_bound hq hr hm t)
  intro t e he
  have he' : T e = t • e := mem_eigenspace_iff.mp he
  have hT : ⟪T v,e⟫_ℝ = ⟪v,T e⟫_ℝ := ht.symmetric v e
  rw [inner_sub_left,inner_sub_left,hT,he',real_inner_smul_left,real_inner_smul_right,hw t e he,
    ← sub_mul,← mul_assoc,ratio_cancel q hr hm]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection

open Submodule Set Module Filter
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    {L M : ℝ}

theorem Family.endpoint_dim (h : Family T C u) (L : ℝ) (x : X) :
    FiniteDimensional ℝ (endpoint (T x) (C x) L) := by
  let := h.finite x L
  exact endpoint_finite _ _ _

namespace Regular

variable {x : X}

theorem acts (g : Regular T C L x) (h : Family T C u)
    [∀ y, FiniteDimensional ℝ (Projection.endpoint (T y) (C y) L)] :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ C y,
      Cut.Acts (T y) (fun t => cutoff L g.M t - cutoff g.q g.r t) v
        ((Projection.endpoint (T y) (C y) L).starProjection v) := by
  filter_upwards [g.left,g.right,g.high_slice] with y hl hr hs
  let := h.finite y L
  let := h.finite y g.r
  let := h.finite y g.M
  have he := low_eq g.upper.le (hs.1.trans hs.2.symm)
  exact fun _ hv => endpoint_acts g.qr g.upper (h.heat y)
    (h.closed y) (h.invariant y) hl hr he hv

theorem control (g : Regular T C L x) (h : Family T C u) :
    ∀ᶠ y in 𝓝 x, ∀ v ∈ C y, ∃ w ∈ C y ⊓ level (T y) L,
      ‖v-w‖ ≤ cost g.r L g.M * ‖T y v - Real.exp (-L) • v‖ := by
  let : ∀ y, FiniteDimensional ℝ (Projection.endpoint (T y) (C y) L) := h.endpoint_dim L
  filter_upwards [g.acts h] with y hy v hv
  exact ⟨_,(Projection.endpoint (T y) (C y) L).starProjection_apply_mem v,
    residual_bound g.qr g.below g.upper (h.heat y) (hy v hv)⟩

end Regular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
