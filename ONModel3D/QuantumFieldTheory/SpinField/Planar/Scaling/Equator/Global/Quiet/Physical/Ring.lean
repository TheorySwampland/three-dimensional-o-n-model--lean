module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Physical.Ring.Upper

/-! At a continuity ratio, bracket the free-state exterior entropy
by two readings of the full physical commutant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set Real Filter Metric MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge (Net)
open Plane (entropy)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {P : Net H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {κ : ℝ}

theorem Observation.ring_limit (q : Observation ν Ω P t) (hκ : κ ∈ Ioo (1:ℝ) 2)
    (hc : ContinuousAt (ring Ω (planeNet P)) κ) (u : ℝ) :
    Tendsto (fun i => exteriorCost (entropy ν) (ball 0 (κ*exp (t i+u)))
        (ball 0 (κ*exp (t i+u)+2*exp (t i+u)))) atTop (𝓝 (ring Ω (planeNet P) κ)) := by
  let N (i : ℕ) := (κ+1)*exp (t i+u)
  have hN (i : ℕ) : 0 < N i :=
    mul_pos (add_pos (zero_lt_one.trans hκ.1) one_pos) (exp_pos _)
  suffices Tendsto (fun i => exteriorCost (entropy ν)
      (magnify (N i) (core κ)) (magnify (N i) (hull κ))) atTop
      (𝓝 (ring Ω (planeNet P) κ)) from
    this.congr fun _ => (ring_scale _ hκ (exp_pos _)).symm
  have h := q.shift hκ u
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨s,hs,_,_,h₁,_,h₂,_⟩ := ring_neighbors hκ hc ha (lt_add_one _)
    exact exterior_lower h hN (Plane.box q.state).exterior q.unit q.planar q.outer q.exterior
      isOpen_ball (window_ball ..) (window_ball ..) isOpen_ball (window_ball ..)
      isOpen_ball (nonempty_ball.mpr (hull_pos hs)) (core_strict hs hκ h₁)
      (subset_closure.trans (core_inside hκ)) (hull_strict hs hκ h₁) h₂
  obtain ⟨_,_,s,hs,_,h₁,_,h₂⟩ := ring_neighbors hκ hc (sub_lt_self _ one_pos) hb
  exact exterior_upper q.state h hN (q.grow hκ u) q.unit q.planar q.exterior
    (window_ball ..) (hull_pos hκ) isOpen_ball isBounded_ball isOpen_ball
    (nonempty_ball.mpr (hull_pos hs)) (core_strict hκ hs h₁) (core_inside hs)
    (hull_strict hκ hs h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
