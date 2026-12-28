module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Orbit.Separation
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform orbit comparison in either direction across a lattice annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open StatisticalMechanics StatisticalMechanics.LayerBridge.Twist NonGaussian
open Stress.Fixed.Construction.WallGate

/-- One strict exponent controls both pin orders and the transverse
response, independently of the center and ambient volume. -/
theorem orbit (ht : Current.BoundedTwist) :
    ∃ γ C : ℝ, ∃ K : ℕ, 1 / 2 < γ ∧ 1 ≤ C ∧ 2 ≤ K ∧
      ∀ (x : Site) (Λ : Finset Site) (r L : ℕ),
        1 ≤ r → K * r ≤ L → move x (box L) ⊆ Λ →
        let A := move x (box r)
        let B := Λ \ move x (box (L - 1))
        let W := graphWeight (Angle.start Λ) (Angle.stop Λ) (fun _ => betaChi)
        let δ := C * ((r : ℝ) / L) ^ γ
        Orbit (region Λ A) (region Λ B) W δ ∧
        Orbit (region Λ B) (region Λ A) W δ ∧ Angle.UniformCross Λ A B δ := by
  obtain ⟨γ, C, K, hγ, hC, hK, h⟩ := Rotation.separation ht
  refine ⟨γ, 32 * C, K, hγ, by linarith, hK, ?_⟩
  intro x Λ r L hr hL _ A B W δ
  obtain ⟨hd, hs, hc⟩ := h x Λ r L hr hL
  let d := C * ((r : ℝ) / L) ^ γ
  have hb : Orbit (region Λ A) (region Λ B) W (32 * d) ∧
      Orbit (region Λ B) (region Λ A) W (32 * d) := by
    apply Rotation.both (Bridge.freeGraph Threshold.betaChi_pos.le Λ)
      (region Λ A) (region Λ B) (region_disjoint hd) hs
    intro t ht'
    rw [Angle.pinField_region, Angle.pinField_region]
    exact hc t ht'
  rw [show δ = 32 * d from mul_assoc _ _ _]
  have hp : 0 ≤ d := by unfold d; positivity
  exact ⟨hb.1, hb.2, hc.mono (show d ≤ 32 * d by linarith)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
