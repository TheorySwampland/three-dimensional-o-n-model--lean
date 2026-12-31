module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Reindex
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Result

/-! Simultaneous limits from a lattice peak. Both the finite-volume
moment estimate and the four-kernel compactness argument use the same
normalized insertion and the same remote functional. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Projection Determinant Direction
open QuantumFieldTheory.SpinField Planar.Scaling.Thermal

variable {β ρ B : ℝ} {F : ℕ → Frame} {s n J : ℕ → ℕ} {X : ℕ → Reading}
  (h : Input β F s n J X ρ B)

include h

theorem Input.shifted :
    Shifted F (mesh s n) s (insertion (XY.freeState β) s n X) :=
  shifted_peak h.peak h.support h.move

theorem Input.predictable (hν : Detect.Row β (XY.freeState β)) :
    Predictable β (mesh s n) (insertion (XY.freeState β) s n X) := by
  have he : insertion (XY.freeState β) s n X =
      fun i => (dyadic (XY.freeState β) s X i (n i))⁻¹ • X i := by
    funext i
    rw [insertion,normalized,mesh_D _ _ _ X]
  rw [he]
  exact Predictable.of_peak hν h.nonneg h.upper h.grow h.support h.initial h.peak

theorem Input.local (hν : Detect.Row β (XY.freeState β)) :
    ∀ y, Local β F (mesh s n) y := by
  obtain ⟨_,_,_,hk⟩ := Moment.compare
  exact h.shifted.local h.scale.grow (hk hν) h.drift.remote (h.predictable hν)

theorem Input.extract (hν : Detect.Row β (XY.freeState β)) (hg : AxialPower β) :
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ m l : Pair, ∃ f g : Triple,
      Limits β (F ∘ u) m l f g ∧
      (∀ x z, x ≠ z → DifferentiableAt ℝ (fun y => m y z) x) ∧
      ∀ x z, x ≠ z → DifferentiableAt ℝ (fun y => l y z) x :=
  Regular.extract h.scale.grow
    (Step.of_moments hν hg h.scale h.shifted h.drift (h.predictable hν))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
