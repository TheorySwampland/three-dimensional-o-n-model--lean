module

public import ONModel3D.StatisticalMechanics.Cylinder.Vacuum.Smooth
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! Uniform continuity of the kernel columns gives equicontinuity on the
unit ball. Arzelà-Ascoli yields compactness of both transfer operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum

open MeasureTheory
open FixedCenter.Large
open scoped InnerProductSpace ComplexConjugate

variable {N L : ℕ+} {β r : ℝ}

open Metric

theorem smooth_dist (β : ℝ) {f : Space N L} (hf : ‖f‖ ≤ 1)
    (s t : Layer N L) :
    dist (smooth N L β f s) (smooth N L β f t) ≤ dist (column N L β s) (column N L β t) := by
  rw [smooth_apply, smooth_apply, dist_eq_norm, dist_eq_norm, ← inner_sub_left]
  exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hf)

theorem compact_smooth (N L : ℕ+) (β : ℝ) : IsCompactOperator (smooth N L β) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Layer N L) ℂ
  let A := (e ∘ smooth N L β) '' closedBall 0 1
  have hc : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 ‖column N L β‖)
      (isCompact_closedBall _ _) A ?_ ?_
    · rintro _ s ⟨f,hf,rfl⟩
      rw [mem_closedBall_zero_iff] at hf ⊢
      change ‖⟪column N L β s, f⟫_ℂ‖ ≤ _
      exact (norm_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hf).trans ((column N L β).norm_coe_le_norm s))
    intro s
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff (a := s)).mp (column N L β).continuous.continuousAt ε hε
    refine ⟨δ,hδ,?_⟩
    rintro t ht ⟨_,f,hf,rfl⟩
    rw [dist_comm]
    exact (smooth_dist β (mem_closedBall_zero_iff.mp hf) t s).trans_lt (hd ht)
  apply (isCompactOperator_iff_image_closedBall_subset_compact (smooth N L β).toLinearMap one_pos).mpr
  refine ⟨_,hc.image e.symm.continuous,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨_,subset_closure (show e (smooth N L β f) ∈ A from ⟨f,hf,rfl⟩), e.symm_apply_apply _⟩

theorem compact_T (N L : ℕ+) (β : ℝ) : IsCompactOperator (T N L β) :=
  (compact_smooth N L β).clm_comp lift

theorem compact_B (N L : ℕ+) (β : ℝ) : IsCompactOperator (B N L β) := by
  have he : (B N L β : Wave N L → Wave N L) = smooth N L β ∘ lift :=
    funext fun f => (smooth_lift β f).symm
  rw [he]
  exact (compact_smooth N L β).comp_clm lift

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Vacuum
end
