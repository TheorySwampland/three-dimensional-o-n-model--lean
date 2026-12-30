module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lift
public import Mathlib.Analysis.Calculus.Deriv.Slope

/-! A normal lattice derivative converges strongly to minus the
time derivative of the represented vector. The initial price is
required on just one earlier wall. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source

open Set Filter Stress.Fixed Peak.Wall.Width
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open WallFilter (grad)
open scoped Topology

variable {ι : Type*} {u : Filter ι} {P : Fiber} {C : Frame P u}
    {N r : ι → ℕ} {X : ι → Observable} {R : ι → ℝ} {t b U : ℝ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {Y : ℝ → H} {v : H}

private theorem backward_limit (hd : HasDerivAt Y v t) :
    Tendsto (fun δ => δ⁻¹ • (Y t - Y (t + δ))) (𝓝[>] (0 : ℝ)) (𝓝 (-v)) := by
  simpa only [← smul_neg, neg_sub] using hd.tendsto_slope_zero_right.neg

theorem axis_gradient [CompleteSpace P.E] (ht : Current.BoundedTwist)
    (hn : Tendsto N u atTop) (hr : Tendsto (fun i => (r i : ℝ) / N i) u (𝓝 b))
    (hb : 0 < b) (hs : 11 * b < t) (hR : Tendsto (fun i => R i / N i) u (𝓝 1))
    (hU : 0 < U) (hx : Priced u r X U)
    (j : P.E →ₗᵢ[ℝ] H) (hy : ∀ s ≥ t, Reading C N j X s (Y s))
    (hd : HasDerivAt Y v t) :
    Reading C N j (fun i => grad (R i) (X i) 2) t (-v) := by
  obtain ⟨x, hj, hv⟩ := hy t le_rfl
  have hl := backward_limit hd
  have hmem : -v ∈ range j := by
    refine j.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    obtain ⟨y, he, _⟩ := hy (t + δ) (le_add_of_nonneg_right (le_of_lt hδ))
    refine ⟨δ⁻¹ • (x - y), ?_⟩
    rw [map_smul, map_sub, hj, he]
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, hz, ?_⟩
  intro q hq
  obtain ⟨A, _, hA⟩ := secant_budget ht hn hr hb hs hR hU hx hq
  have hm : Tendsto (fun δ => A * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h₀ : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using h₀.const_mul A
  have hnear := hm.add (hl.dist (tendsto_const_nhds (x := -v)))
  rw [dist_self, zero_add] at hnear
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hδ, he'⟩ := (Eventually.and
    (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin)
    (hnear.eventually_lt_const he)).exists
  obtain ⟨a, b, c, ha, hb', hc, hbound⟩ := hA _ hδ
  obtain ⟨y, hj', hw⟩ := hy (t + δ) (le_add_of_nonneg_right hδ.le)
  have hu := (secant_distance (hv _ ha) (hw _ hb') hc z).const_add (A * δ)
  rw [← j.isometry.dist_eq, map_smul, map_sub, hj, hj', hz] at hu
  filter_upwards [hbound, hu.eventually_lt_const he'] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hi le_rfl).trans_lt hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source
