module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Joint arm decay from the single-color rate and the endpoint count tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm

open NonGaussian Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Gap.Arm
open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open XY.Current (internalBonds)

open Filter WallGate

/-- The same decay estimate holds in every finite free volume containing
the tested annulus. The cutoff in the inner scale is uniform in the volume. -/
theorem annular_rate (ht : Current.BoundedTwist) :
    ∃ a C K : ℝ, 2 < a ∧ 0 ≤ C ∧
      ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L → K * t ≤ L →
        ∀ Λ : Finset Site, window t L ⊆ Λ →
          loss Λ (window t L) (cubeWall (64 * t)) (cubeWall L) ≤
            C * ((t : ℝ) / L) ^ a := by
  obtain ⟨σ, C, K, hσ, hC, _, hp, _⟩ := Thin.power ht
  have hσ' : 0 < σ := by linarith
  obtain ⟨P, hP, htail⟩ := Tail.annulus_tail hσ' hC.le hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let D := C * (1024 : ℝ) ^ σ
  refine ⟨σ * 4, 2 * P * (2 * D) ^ 4, 1024 * K, by linarith, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N] with t ht' hNt L hL hfar Λ hd
  have ha : box L \ box (64 * t - 1) ⊆ window t L := by
    intro x hx
    obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨h, fun he => hn
      (Band.Bridge.box_mono (by omega : 4 * t ≤ 64 * t - 1) he)⟩
  have hc := Band.strict_power_all (u := t) hp hσ'.le hC.le ht' hL hfar
  have hm := Band.many (by omega : 1 ≤ 64 * t) hL Finset.sdiff_subset ha hd (by positivity) hc
  have hb := hm.pairEstimate.of_tail
    (hN (64 * t) (by omega) (4 * t) L (by omega) (by omega) Λ hd) hP.le (by omega) hL
  unfold loss
  rw [XY.freeLaw, ContactGrid.aligned_exterior]
  refine hb.trans_eq ?_
  have he : ((t : ℝ) / L) ^ (σ * 4) = (((t : ℝ) / L) ^ σ) ^ 4 := by
    simpa using Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ) / L) σ 4
  rw [he]
  dsimp only [D]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm
end
