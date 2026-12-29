module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Arm
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Probe.Arm
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The conditional mean of a single spin is bounded by the magnetic
leg at the radius of its actual update box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram
open Equator.Window.Prediction (siteTest)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Thermal.Dose (arm_translate)

theorem spin_bound :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (b : Length.Band) (y : Site) (d : ℕ),
      1 ≤ d → (8 : ℝ) * d * m b ≤ 1 → ∀ (σ : SpinConfiguration 2) (i : Fin 2),
      |∫ τ, (τ y).val i ∂(updateLaw b (move y (box d)) σ).toMeasure| ≤
        K * leg (XY.freeState b) d := by
  obtain ⟨K, hK, hrad⟩ := Infrared.Panel.White.Pilot.arm_radius Current.bounded_twist
  refine ⟨K, hK, fun b y d hd hm σ i => ?_⟩
  have hb := (Length.in_band b.property).1.le
  have hmass : (d : ℝ) * m b ≤ 1 := by linarith only [hm]
  change |∫ τ, siteTest y i τ ∂(updateLaw b (move y (box d)) σ).toMeasure| ≤ _
  rw [integral_updateLaw]
  exact (Infrared.Panel.White.Probe.site_bound hb
      (Infrared.Panel.White.Probe.center y d) i σ).trans
    ((arm_translate b (box d) y).le.trans (hrad b d d hd le_rfl (by omega) hmass))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
