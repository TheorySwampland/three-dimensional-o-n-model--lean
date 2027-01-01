module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Curry

/-! Smooth parameter dependence of a source restricted to a compact
set. No regularity of the boundary of the set is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Filter
open scoped Topology ContDiff

namespace Response

variable {E F Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Type} [TopologicalSpace K] [CompactSpace K]

variable (p : C(K,Y)) {f : E × Y → F}

def slice (h : ContDiff ℝ ∞ f) (x : E) : C(K,F) :=
  ⟨fun k => f (x,p k),h.continuous.comp (continuous_const.prodMk p.continuous)⟩

omit [CompactSpace K] in
theorem continuous_slice (h : ContDiff ℝ ∞ f) : Continuous (slice p h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (h.continuous.comp
    (continuous_fst.prodMk (p.continuous.comp continuous_snd)))

def partialFirst (f : E × Y → F) (z : E × Y) : E →L[ℝ] F :=
  (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E Y)

theorem first (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (partialFirst f) :=
  (contDiff_infty_iff_fderiv.mp h).2.clm_comp contDiff_const

theorem slice_deriv (h : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (slice p h) (turn (slice p (first h) x)) x := by
  refine uniform ?_ (continuous_slice p (first h)) x
  intro y k
  exact ((contDiff_infty_iff_fderiv.mp h).1 (y,p k)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const (p k) y))

theorem slice_order (n : ℕ) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ n (slice p h) := by
  induction n generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_slice p h)
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (slice_deriv p h x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (slice p h) = turn ∘ slice p (first h) from
      funext fun x => (slice_deriv p h x).fderiv]
    exact turn.contDiff.comp (ih (first h))

theorem smooth_slice (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (slice p h) :=
  contDiff_infty.mpr fun n => slice_order p n h

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
