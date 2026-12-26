module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Transfer

/-! At the endpoint the same two continuum windows would have a
positive lower bound at every sufficiently small width. This contradicts
the vanishing of the two simultaneous same-sign collisions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Filter
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem strict_of_double_of_records (h : Input ν S z μ Δ)
    (hg : GridLimit ν z (powerKernel Δ)) (hd : DoubleCollision μ)
    (ht : TwoScale ν) (hr : Δ = 3 / 4 → Records ν) : Δ < 3 / 4 := by
  refine lt_of_le_of_ne h.upper fun he => ?_
  obtain ⟨ε, hε, hbound⟩ := uniform_lower (he ▸ h) (he ▸ hg) ht (hr he)
  have hv := hd 0 target target_ne_zero.symm near far near_concentrates far_concentrates
  have hh : ε ≤ (0 : ℂ).re := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hv)
    ((eventually_ge_atTop 2).mono hbound)
  exact hε.not_ge hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
