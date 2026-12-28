module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Power.Label.Smoothing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Radial.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

/-! The arm average uses the same labels as the angular table.
A common bounded time density lets one use exactly the local
integrability already needed for the radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Power

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The sum counts both translated arm deficits with full weight. -/
def armTable (L : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (μ : Measure Ω) (x y : Ω → ℝ) (v t : ℝ) :=
  ∫ r, L v (t + x r) - X (t + x r) + (L v (t + y r) - X (t + y r)) ∂μ

variable {M : ℝ → ℝ → ℝ → ℝ} {B R : ℝ} {μ : Measure Ω} {x y : Ω → ℝ}
  {L g : ℝ → ℝ → ℝ} {X : ℝ → ℝ} {b : ℕ → ℝ}

theorem Label.arms (h : Label M B μ x y R) (hx : Density μ x) (hy : Density μ y)
    (he : Radial.Estimate L X g b B) :
    Window.Pulse.Average L X (armTable L X μ x y) μ x y := by
  obtain ⟨a, ha⟩ := exists_nat_ge R
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with v hv
  refine .of_forall fun t => ?_
  have hi := he.arm v hv t a
  have h₁ := hx.integrable h.left (h.support.mono fun _ hr => hr.1.trans ha) hi
  have h₂ := hy.integrable h.right (h.support.mono fun _ hr => hr.2.trans ha) hi
  exact ⟨h₁.add h₂, rfl⟩

end Power

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
