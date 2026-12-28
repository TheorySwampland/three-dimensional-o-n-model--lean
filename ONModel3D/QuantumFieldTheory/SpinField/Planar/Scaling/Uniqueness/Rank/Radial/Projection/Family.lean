module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection.Filter
public import Mathlib.Topology.Instances.Matrix

/-!
# Scalar data for varying magnetic preparations

Only the integer heat moments of fixed preparations enter continuity.
No comparison operator between two reflection spaces is needed.
-/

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

structure Family (T : ∀ x, E x →L[ℝ] E x) (C : ∀ x, Submodule ℝ (E x))
    (u : ∀ x, I → E x) : Prop where
  heat : ∀ x, Cut.Heat (T x)
  finite : ∀ x L, FiniteDimensional ℝ (band (T x) L)
  closed : ∀ x, IsClosed (C x : Set (E x))
  invariant : ∀ x, ∀ v ∈ C x, T x v ∈ C x
  mem : ∀ x i, u x i ∈ C x
  separates : ∀ x, Separates (C x) (u x)
  moments : ∀ (n : ℕ) i j, Continuous (fun x => ⟪(T x ^ n) (u x i),u x j⟫_ℝ)

namespace Family

variable (h : Family T C u)

include h

theorem low_dim (L : ℝ) (x : X) : FiniteDimensional ℝ (low (T x) (C x) L) := by
  let := h.finite x L
  exact low_finite (T x) (C x) L

theorem heat_moment (n : ℕ) (a b : I →₀ ℝ) :
    Continuous (fun x => ⟪(T x ^ n) (combine (u x) a),combine (u x) b⟫_ℝ) := by
  simp only [combine,Finsupp.sum,map_sum,map_smul,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_const.mul (h.moments n i j))

theorem total_norm (a : I →₀ ℝ) : Continuous (fun x => ‖combine (u x) a‖) := by
  have ha := h.heat_moment 0 a a
  simp only [pow_zero,one_apply_eq_self,real_inner_self_eq_norm_sq] at ha
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using ha.sqrt

variable [∀ x, FiniteDimensional ℝ (low (T x) (C x) L)]

theorem low_pair (hr : L < M) (hg : ∀ x, low (T x) (C x) L = low (T x) (C x) M)
    (a b : I →₀ ℝ) :
    Continuous (fun x => ⟪(low (T x) (C x) L).orthogonalProjectionOnto (combine (u x) a),
      (low (T x) (C x) L).orthogonalProjectionOnto (combine (u x) b)⟫_ℝ) := by
  let : ∀ x, FiniteDimensional ℝ (band (T x) M) := fun x => h.finite x M
  have ha (c : I →₀ ℝ) (x : X) := low_acts hr (h.heat x) (h.closed x) (h.invariant x)
    (hg x) (combine_mem (h.mem x) c)
  have hh := Cut.continuous_pair h.heat (h.total_norm a) (h.total_norm b) (fun n => h.heat_moment n a b)
    (cutoff_continuous _ _) (ha a) (cutoff_continuous _ _) (ha b)
  exact hh

theorem tail (hr : L < M) (hg : ∀ x, low (T x) (C x) L = low (T x) (C x) M) (a : I →₀ ℝ) :
    Continuous (fun x => ‖combine (u x) a - (low (T x) (C x) L).starProjection
      (combine (u x) a)‖) := by
  have ha := h.low_pair hr hg a a
  simp only [real_inner_self_eq_norm_sq] at ha
  have hc := (((h.total_norm a).pow 2).sub ha).sqrt
  refine hc.congr fun x => ?_
  change Real.sqrt (‖combine (u x) a‖^2 -
    ‖(low (T x) (C x) L).starProjection (combine (u x) a)‖^2) = _
  rw [(low (T x) (C x) L).norm_sq_eq_add_norm_sq_starProjection,
    Submodule.starProjection_orthogonal_val,add_sub_cancel_left,Real.sqrt_sq (norm_nonneg _)]

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Projection
end
