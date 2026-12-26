module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Definition

/-! Shrinking probability bumps are concentrating sequences in the
Euclidean radius of the problem, even with no prescribed profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

theorem concentrates_of_bumps {f : ℕ → RealTest} {x : Point 2} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ j, IsUnitBumpAt (f j) x (r j)) :
    Concentrates f x := by
  refine ⟨fun j => ⟨(hf j).hasCompactSupport, (hf j).nonneg, (hf j).mass⟩, fun ε hε => ?_⟩
  have h : ∀ᶠ u in 𝓝 x, radius (u-x) < ε :=
    (radius_continuous.comp (continuous_id.sub continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa [radius]))
  obtain ⟨δ,hδ,hu⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [hr.eventually_lt_const hδ] with j hj y hy
  have hy' : y ∈ Metric.closedBall x (r j) :=
    closure_minimal (hf j).support Metric.isClosed_closedBall hy
  exact hu ((Metric.mem_closedBall.mp hy').trans_lt hj)

def bump (x : Point 2) (j : ℕ) : RealTest :=
  unitBumpTest x (Rotation.radius j) (Rotation.radius_pos j)

theorem bump_at (x : Point 2) (j : ℕ) : IsUnitBumpAt (bump x j) x (Rotation.radius j) :=
  isUnitBumpAt_unitBumpTest _ _ _

theorem bump_concentrates (x : Point 2) : Concentrates (bump x) x :=
  concentrates_of_bumps Rotation.radius_tendsto (bump_at x)

theorem exists_concentrates (x : Point 2) : ∃ f : ℕ → RealTest, Concentrates f x :=
  ⟨bump x, bump_concentrates x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
end
