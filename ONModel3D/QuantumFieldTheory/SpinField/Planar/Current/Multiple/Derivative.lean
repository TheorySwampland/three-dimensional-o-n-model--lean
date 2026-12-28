module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Smooth

/-!
# The limit commutes with position derivatives

The limits of all derivatives fit together as the derivatives of one
smooth function. The convergence to them is uniform on compact sets.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped RealInnerProductSpace
open Metric Function Filter
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {B : ℝ} {C S : Type} [Fintype C] [Fintype S] [DecidableEq C]
    {v : C → Point 2} {x : C ⊕ S → Point 2}

private def unit [DecidableEq S] (k : C ⊕ S) (d : Fin 3) : C ⊕ S → Point 2 :=
  Pi.single k (Pi.single d 1)

private def coord (k : C ⊕ S) (d : Fin 3) : (C ⊕ S → Point 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) d).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ⊕ S => Point 2) k)

private theorem clm_expand [DecidableEq S] (T : (C ⊕ S → Point 2) →L[ℝ] ℝ) :
    T = ∑ k, ∑ d, T (unit k d) • coord k d := by
  refine ContinuousLinearMap.ext fun e => ?_
  have he : e = ∑ k, ∑ d, e k d • unit k d := by
    funext j m
    simp only [Finset.sum_apply, Pi.smul_apply, unit, smul_eq_mul]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm]) (by simp)]
    simp [Pi.single_apply]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun d _ => mul_comm _ _


/-- The candidate for the derivative of a limit. -/
private def tangent [DecidableEq S] (K : Kernel 2) (Δ B : ℝ) (l : S → Fin 2)
    (L : List (C ⊕ S → Point 2)) (v : C → Point 2) (x : C ⊕ S → Point 2) :
    (C ⊕ S → Point 2) →L[ℝ] ℝ :=
  ∑ k, ∑ d, limitOf K Δ B l (unit k d :: L) v x • coord k d

private theorem tangent_uniform [DecidableEq S] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (h : IsConformalScalingLimit ν S₀ z μ M W K Δ)
    (ht : Current.BoundedTwist) (B : ℝ) (l : S → Fin 2) (L : List (C ⊕ S → Point 2))
    (hv : ∀ c, radius (v c) = 1) {A : Set (C ⊕ S → Point 2)} (hA : IsCompact A)
    (hi : ∀ x ∈ A, Injective x) :
    TendstoUniformlyOn (fun w y => fderiv ℝ (along L (packed K Δ B v w l)) y)
      (tangent K Δ B l L v) (small C) A := by
  let N := ∑ k : C ⊕ S, ∑ d : Fin 3, ‖(coord k d : (C ⊕ S → Point 2) →L[ℝ] ℝ)‖
  have hN : 0 ≤ N := by positivity
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have hu (k : C ⊕ S) (d : Fin 3) := Metric.tendstoUniformlyOn_iff.mp
    (limitOf_uniform hν hS h ht B l (unit k d :: L) hA hi) (ε/(N+1)) (by positivity)
  filter_upwards [eventually_all.mpr fun k => eventually_all.mpr (hu k)] with w hw y hy
  rw [dist_eq_norm, tangent, clm_expand (fderiv ℝ (along L (packed K Δ B v w l)) y),
    ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (b := ε/(N+1) * N) ?_ ?_
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    have hc (a b : ℝ) (T : (C ⊕ S → Point 2) →L[ℝ] ℝ) : ‖a • T - b • T‖ = dist a b * ‖T‖ := by
      have hs : a • T - b • T = (a - b) • T := (sub_smul a b T).symm
      rw [hs, norm_smul, dist_eq_norm]
    rw [hc]
    exact mul_le_mul_of_nonneg_right (hw k d (y, v) ⟨hy, hv⟩).le (norm_nonneg _)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

private theorem limitOf_fderiv [DecidableEq S] (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S₀) (h : IsConformalScalingLimit ν S₀ z μ M W K Δ)
    (ht : Current.BoundedTwist) (B : ℝ) (l : S → Fin 2) (L : List (C ⊕ S → Point 2))
    (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    HasFDerivAt (limitOf K Δ B l L v) (tangent K Δ B l L v x) x := by
  obtain ⟨U, hU, hxU, hUi, hs⟩ := packed_smooth h B l hv hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hxU)
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (l := small C)
    (f := fun w => along L (packed K Δ B v w l))
    (f' := fun w y => fderiv ℝ (along L (packed K Δ B v w l)) y) ?_ ?_ ?_
  · exact ((tangent_uniform hν hS h ht B l L hv (isCompact_closedBall x r)
      fun y hy => hUi y (hsub hy)).tendstoUniformlyOnFilter).mono_right
        (le_principal_iff.mpr (closedBall_mem_nhds x hr))
  · filter_upwards [hs.prod_mk (hU.mem_nhds hxU)] with p hp
    exact (along_differentiable hU hp.1 L hp.2).hasFDerivAt
  · filter_upwards [hU.mem_nhds hxU] with y hy
    exact limitOf_tendsto hν hS h ht B l L hv (hUi y hy)

theorem limitOf_cons (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (e : C ⊕ S → Point 2) (L : List (C ⊕ S → Point 2))
    (hv : ∀ c, radius (v c) = 1) (hx : Injective x) :
    limitOf K Δ B l (e :: L) v x = fderiv ℝ (limitOf K Δ B l L v) x e := by
  classical
  rw [(limitOf_fderiv hν hS h ht B l L hv hx).fderiv]
  have hu := (tangent_uniform hν hS h ht B l L hv isCompact_singleton
    (by simpa using hx)).tendsto_at rfl
  exact tendsto_nhds_unique (limitOf_tendsto hν hS h ht B l (e :: L) hv hx)
    (((ContinuousLinearMap.apply ℝ ℝ e).continuous.tendsto _).comp hu)

/-- Limits of derivatives are derivatives of the limit. -/
theorem limitOf_along (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (L : List (C ⊕ S → Point 2)) (hv : ∀ c, radius (v c) = 1) :
    Set.EqOn (limitOf K Δ B l L v) (along L (limitOf K Δ B l [] v)) {x | Injective x} := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons e L ih =>
    intro x hx
    rw [limitOf_cons hν hS h ht B l e L hv hx, along_cons_apply,
      (ih.eventuallyEq_of_mem (open_injective.mem_nhds hx)).fderiv_eq]

theorem limitOf_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (l : S → Fin 2) (L : List (C ⊕ S → Point 2)) (hv : ∀ c, radius (v c) = 1)
    (hx : Injective x) : ContDiffAt ℝ ∞ (limitOf K Δ B l L v) x := by
  classical
  refine contDiffAt_infty.mpr fun n => ?_
  induction n generalizing L with
  | zero =>
    refine contDiffAt_zero.mpr ⟨{x | Injective x}, open_injective.mem_nhds hx, fun y hy => ?_⟩
    exact (limitOf_fderiv hν hS h ht B l L hv hy).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨tangent K Δ B l L v, ⟨{x | Injective x}, open_injective.mem_nhds hx, fun y hy =>
      limitOf_fderiv hν hS h ht B l L hv hy⟩, ?_⟩
    exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun d _ => (ih _).smul contDiffAt_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple
end
