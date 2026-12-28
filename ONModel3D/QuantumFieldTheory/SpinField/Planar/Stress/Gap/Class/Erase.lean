module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Layer.Null

/-!
# Passing a shell integral through the null quotient

The active tensor can change from one quadrature point to the next.
The number of distinct polarizations is fixed, so the estimates for
their physical predictions can be combined before summing the weights.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Class.Contour

variable {U V Y : PointSource n}

theorem vanishes (P : Contour n) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : U.Null) (hy : Y.Degree 3) :
    Tendsto (fun j => P.integral ν Y j (U.X j)) atTop (𝓝 0) := by
  obtain ⟨u, hu', hsep⟩ := P.apart
  obtain ⟨B, hB, hb⟩ := P.mass
  obtain ⟨C, hC, hc⟩ := wall_of_twist hν ht 3
  have hr := PointSource.fraction_limit hn hu'
  obtain ⟨A, hA, ha⟩ := hy.bounded_at_radius hn ht hu' hr
  choose D hD hd using fun i => (P.cubic i).bounded_at_radius hn ht hu' hr
  let E := ∑ i, D i
  have hle (i : Fin P.faces) : D i ≤ E :=
    Finset.single_le_sum (f := D) (fun k _ => (hD k).le) (Finset.mem_univ _)
  have h := (((hu _ hu').mul_const E).mul_const A).const_mul C
  have hlim := h.const_mul B
  rw [zero_mul, zero_mul, mul_zero, mul_zero] at hlim
  have hg := fraction_grows hn hu'
  refine Metric.tendsto_nhds.mpr fun d hd' => ?_
  filter_upwards [hsep, hb, hg.eventually hc, hg.eventually_gt_atTop 0, ha,
    eventually_all.mpr hd, U.support_fraction hu', Y.support_fraction hu',
    eventually_all.mpr (fun i => (P.active i).support_fraction hu'),
    hlim.eventually_lt_const hd'] with j hs hmass hwall hpos h₁ h₂ hU hY h₃ hj
  rw [Real.dist_eq, sub_zero]
  let t := ⌊u * n j⌋₊
  let L := C * (prediction (U.X j) t * E * A)
  have hE : 0 ≤ E := Finset.sum_nonneg fun i _ => (hD i).le
  have hl : 0 ≤ L := mul_nonneg hC.le (mul_nonneg
    (mul_nonneg (prediction_nonneg ..) hE) hA.le)
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt (lt_of_le_of_lt ?_ hj)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass hl)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  let k := P.index j i
  have hD' := (h₂ k).trans (hle k)
  refine (triple_bound hν hpos (hwall _ (hs i)) (hs i) (U.bounded j)
    ((P.active k).bounded j) (Y.bounded j) (dependsOn_box_mono hU (U.support j))
    (dependsOn_box_mono (h₃ k) ((P.active k).support j))
    (dependsOn_box_mono hY (Y.support j))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left hD' (prediction_nonneg ..)) h₁ (prediction_nonneg ..)
    (mul_nonneg (prediction_nonneg ..) hE)) hC.le

theorem transfer (P : Contour n) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : (U.sub V).Null) (hy : Y.Degree 3)
    (hz : Tendsto (fun j => P.integral ν Y j (V.X j)) atTop (𝓝 0)) :
    Tendsto (fun j => P.integral ν Y j (U.X j)) atTop (𝓝 0) := by
  have h := (P.vanishes hν ht hn hu hy).add hz
  rw [zero_add] at h
  refine h.congr fun j => ?_
  change P.integral ν Y j (U.X j - V.X j) + P.integral ν Y j (V.X j) = _
  rw [P.integral_sub ν Y j (U.bounded j) (V.bounded j), sub_add_cancel]

end Class.Contour

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
