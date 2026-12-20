module

public import QFTInfra.Foundation.TestFunction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.MetricSpace.Cauchy

/-! Continuous versions on the punctured real slice. At a nonzero point,
comparison with a nearby convergence point makes the sequence Cauchy.
Passing the same local estimate to the limit gives continuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {C D : Point 2 → ℝ}

theorem exists_continuous_version {u : ℕ → Point 2 → ℝ}
    (ha : ∀ᵐ x ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (C x)))
    (he : ∀ x : Point 2, x ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in atTop, ∀ y, dist y x < δ → dist (u n y) (u n x) < ε) :
    ∃ G : Point 2 → ℝ, C =ᵐ[volume] G ∧ (∀ x, x ≠ 0 → ContinuousAt G x) ∧
      ∀ x, x ≠ 0 → Tendsto (fun n => u n x) atTop (𝓝 (G x)) := by
  let G (x : Point 2) := limUnder atTop (fun n => u n x)
  have ht (x : Point 2) (hx : x ≠ 0) : Tendsto (fun n => u n x) atTop (𝓝 (G x)) := by
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    have hε' : 0 < ε / 3 := by positivity
    obtain ⟨δ,hδ,hnear⟩ := he x hx (ε / 3) hε'
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (Measure.dense_of_ae ha x) δ hδ
    rw [dist_comm] at hxy
    change Tendsto (fun n => u n y) atTop (𝓝 (C y)) at hy
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 3) hε'
    obtain ⟨N,hN⟩ := eventually_atTop.1 hnear
    refine ⟨max M N, fun m hm n hn => ?_⟩
    have h₁ := hN m (le_max_right _ _ |>.trans hm) y hxy
    have h₂ := hN n (le_max_right _ _ |>.trans hn) y hxy
    have h₃ := hM m (le_max_left _ _ |>.trans hm) n (le_max_left _ _ |>.trans hn)
    exact (dist_triangle4_left (u m y) (u n y) (u m x) (u n x)).trans_lt (by linarith)
  refine ⟨G, ha.mono fun x hx => hx.limUnder_eq.symm, ?_, ht⟩
  intro x hx
  refine Metric.continuousAt_iff.mpr ?_
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := he x hx (ε / 2) (half_pos hε)
  refine ⟨min δ (dist 0 x), lt_min hδ (dist_pos.mpr hx.symm), ?_⟩
  intro y hy
  obtain ⟨hyδ,hyx⟩ := lt_min_iff.mp hy
  have hy0 : y ≠ 0 := fun h => (ne_of_lt hyx) (by rw [h])
  exact lt_of_le_of_lt (le_of_tendsto ((ht y hy0).dist (ht x hx))
    (hnear.mono fun n hn => (hn y hyδ).le)) (half_lt_self hε)

theorem eq_of_ae_off_zero (he : C =ᵐ[volume] D)
    (hC : ∀ x, x ≠ 0 → ContinuousAt C x) (hD : ∀ x, x ≠ 0 → ContinuousAt D x) :
    ∀ x, x ≠ 0 → C x = D x := by
  intro x hx
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae he) (isOpen_compl_singleton (x := 0))
    (fun y hy => (hC y hy).continuousWithinAt) (fun y hy => (hD y hy).continuousWithinAt) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation
end
