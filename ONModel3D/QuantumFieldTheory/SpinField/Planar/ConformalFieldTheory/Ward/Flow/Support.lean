module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Flow.Map
import Mathlib.Tactic.Linarith

/-! Near time zero the cutoff does not affect the transported tests
inside any fixed compact region. The closed supports remain in any
preassigned open neighborhood of their original supports. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward

open Critical Filter Metric QFTInfra.Foundation
open scoped Topology

private theorem point_continuous_zero (x : Point 2) :
    ContinuousAt (fun p : ℝ × Point 2 => flowPoint p.1 p.2) (0, x) :=
  (point_smooth (p := (0, x)) (by simp)).continuousAt

theorem eventually_near {K : Set (Point 2)} (hk : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, dist x (flowPoint s x) < ε := by
  refine hk.eventually_forall_of_forall_eventually fun x _ => ?_
  exact (continuousAt_snd.dist (point_continuous_zero x)).eventually
    (gt_mem_nhds (by simpa using hε))

/-- The formula without a cutoff on a given compact set holds uniformly
over all inputs in the small box. -/
theorem eventually_formula {K : Set (Point 2)} (hk : IsCompact K)
    {r : ℝ} (hr : r < 1/4) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ (Δ : ℝ) (f : RealTest), tsupport ⇑f ⊆ closedBall 0 r →
      ∀ x ∈ K, flow Δ s f x = flowFactor s x ^ (3 - Δ) * f (flowPoint s x) := by
  filter_upwards [eventually_near hk (sub_pos.mpr hr)] with s hs Δ f hf x hx
  rw [flow_apply]
  by_cases he : f (flowPoint s x) = 0
  · rw [he, mul_zero, mul_zero]
  have hm := mem_closedBall.mp (hf (subset_tsupport _ he))
  have h : x ∈ closedBall (0 : Point 2) (1/4) := by
    rw [mem_closedBall]
    linarith only [dist_triangle x (flowPoint s x) 0, hs x hx, hm]
  rw [flowCut.one_of_mem_closedBall h, one_mul]

theorem flow_support {x : Point 2} {s Δ : ℝ} {f : RealTest}
    (hx : x ∈ tsupport ⇑(flow Δ s f)) : flowPoint s x ∈ tsupport ⇑f := by
  have hm := value_support Δ s f hx
  rw [flowCut.tsupport_eq] at hm
  have ht : ContinuousAt (flowPoint s) x :=
    (point_smooth (p := (s, x)) (flowDenom_pos s hm).ne').continuousAt.comp
      (continuousAt_const.prodMk_nhds continuousAt_id)
  by_contra hn
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
  simp only [flow_apply, hy, Pi.zero_apply, mul_zero]

theorem eventually_support {U : Set (Point 2)} (hu : IsOpen U) {f : RealTest}
    (hf : tsupport ⇑f ⊆ U) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ Δ, tsupport ⇑(flow Δ s f) ⊆ U := by
  have ha : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ tsupport ⇑flowCut,
      x ∈ U ∨ flowPoint s x ∉ tsupport ⇑f := by
    refine flowCut.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually
      fun x _ => ?_
    by_cases hx : x ∈ U
    · exact (continuousAt_snd.eventually (hu.eventually_mem hx)).mono fun _ hy => Or.inl hy
    have hn : flowPoint 0 x ∈ (tsupport ⇑f)ᶜ := by
      rw [flowPoint_zero]
      exact fun h => hx (hf h)
    exact ((point_continuous_zero x).eventually
      ((isClosed_tsupport _).isOpen_compl.eventually_mem hn)).mono fun _ h => Or.inr h
  filter_upwards [ha] with s hs Δ x hx
  exact (hs x (value_support Δ s f hx)).resolve_right (not_not.mpr (flow_support hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward
