module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Residual

/-! Continuity of the exact endpoint projection, including the discarded
tail of a preparation. On a single neighborhood both spectral cutoffs
are common to all the preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Regular

open Submodule Set Module Filter
open Selection.Threshold Selection.Threshold.Transport
open scoped Topology InnerProductSpace

variable {X I : Type*} [TopologicalSpace X] {E : X → Type*}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
    {T : ∀ x, E x →L[ℝ] E x} {C : ∀ x, Submodule ℝ (E x)} {u : ∀ x, I → E x}
    {L : ℝ} {x : X}
    [∀ y, FiniteDimensional ℝ (Projection.endpoint (T y) (C y) L)]
    (g : Regular T C L x) (h : Family T C u)

include g h

theorem pair (a b : I →₀ ℝ) :
    ContinuousAt (fun y => ⟪(Projection.endpoint (T y) (C y) L).orthogonalProjectionOnto
      (combine (u y) a), (Projection.endpoint (T y) (C y) L).orthogonalProjectionOnto
      (combine (u y) b)⟫_ℝ) x := by
  let f (t : ℝ) := cutoff L g.M t - cutoff g.q g.r t
  let s := {y | ∀ v ∈ C y, Cut.Acts (T y) f v
    ((Projection.endpoint (T y) (C y) L).starProjection v)}
  have hs : s ∈ 𝓝 x := g.acts h
  have hf : ContinuousOn f (Icc (-1:ℝ) 1) :=
    (cutoff_continuous _ _).sub (cutoff_continuous _ _)
  have ha (c : I →₀ ℝ) (y : s) := y.property _ (combine_mem (h.mem y) c)
  have r := h.restrict s
  have hh := Cut.continuous_pair r.heat (r.total_norm a) (r.total_norm b)
    (fun n => r.heat_moment n a b) hf (ha a) hf (ha b)
  exact ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.mpr hh) hs

theorem tail (a : I →₀ ℝ) :
    ContinuousAt (fun y => ‖combine (u y) a - (Projection.endpoint (T y) (C y) L).starProjection
      (combine (u y) a)‖) x := by
  have ha := g.pair h a a
  simp only [real_inner_self_eq_norm_sq] at ha
  have hc := (((h.total_norm a).continuousAt.pow 2).sub ha).sqrt
  refine hc.congr (.of_forall fun y => ?_)
  let W := Projection.endpoint (T y) (C y) L
  change Real.sqrt (‖combine (u y) a‖^2 - ‖W.starProjection (combine (u y) a)‖^2) = _
  rw [W.norm_sq_eq_add_norm_sq_starProjection,Submodule.starProjection_orthogonal_val,
    add_sub_cancel_left,Real.sqrt_sq (norm_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Regular
end
