module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Coefficient

/-! The real cumulant detects a strict defect for a three-plus-one choice
of windows. In complex covariance units this excludes saturation of the
two Gaussian pairings in the common collision limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

theorem Input.strict_collisionLaw {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ) :
    ∃ b : ℕ → ℝ, CollisionLaw μ Δ b ∧ b 2 < 2 := by
  obtain ⟨b, hb⟩ := h.collisionLaw hu
  exact ⟨b, hb, hb.two_lt_two h hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
