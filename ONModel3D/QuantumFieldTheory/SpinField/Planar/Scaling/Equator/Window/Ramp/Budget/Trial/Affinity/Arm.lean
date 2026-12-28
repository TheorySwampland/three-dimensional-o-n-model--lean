module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Translation

/-! Uniform two-ended four-arm loss for arbitrary translated free volumes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

/-- Both orientations of the single-ended test have a strictly better
than quadratic power, with one constant for all volumes and centers. -/
theorem bound (ht : Current.BoundedTwist) :
    ∃ a C : ℝ, 2 < a ∧ 1 ≤ C ∧ ∀ (x : Site) (Λ : Finset Site) (r L : ℕ),
      1 ≤ r → r ≤ L → move x (box L) ⊆ Λ →
        loss Λ (move x (box L)) (move x (box r)) (move x (cubeWall L)) ≤
          C * ((r : ℝ) / L) ^ a ∧
        loss Λ (Λ \ move x (box (r - 1))) (Λ \ move x (box (L - 1)))
          (move x (cubeWall r)) ≤ C * ((r : ℝ) / L) ^ a := by
  obtain ⟨a, C, ha, hC, h⟩ := centered_bound ht
  refine ⟨a, C, ha, hC, ?_⟩
  intro x Λ r L hr hrL hΛ
  let Ω := move (-x) Λ
  have he : move x Ω = Λ := by
    ext y
    simpa only [Ω, add_neg_cancel_left] using
      (mem_move (Λ := Ω) x (-x + y)).trans (mem_move (Λ := Λ) (-x) y)
  have hΩ : box L ⊆ Ω := by
    intro y hy
    exact (mem_move x y).mp (show x + y ∈ move x Ω by
      rw [he]
      exact hΛ ((mem_move x y).mpr hy))
  obtain ⟨h₁, h₂⟩ := h Ω r L hr hrL hΩ
  have hs (B : Finset Site) : move x (Ω \ B) = move x Ω \ move x B :=
    Finset.map_sdiff _ _
  rw [← he, ← hs, ← hs, loss_move, loss_move]
  exact ⟨h₁, h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
