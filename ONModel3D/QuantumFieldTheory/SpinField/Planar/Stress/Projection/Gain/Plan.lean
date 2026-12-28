module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Nine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Design
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Calibration
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! White prediction directly in the critical free state. Both the
calibration and the product comparison are fixed before the trial
grid is selected. There is no magnetic scaling limit in this step. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar

open Critical NonGaussian MeasureTheory Filter
open Scaling.Equator.Window Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}

namespace Scaling.Equator.Window.Ramp.Budget

theorem steps_of_twist (ht : Current.BoundedTwist) {m : ℕ}
    (hp : ∀ C : ℝ, 0 < C → ∃ (d : Rate) (K : ℝ), 0 ≤ K ∧ C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
        Plans hν 3 4 K d c r (B.biUnion rect)) :
    ∃ d : Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
      Step d (White.table hν (susceptibility ν r)) c r (B.biUnion rect) := by
  obtain ⟨C,hC,hc⟩ := cover_of_twist hν ht
  obtain ⟨d,K,hK,he,hp⟩ := hp C hC
  obtain ⟨_,_,_,a⟩ := Bridge.calibration_of_twist hν ht
  exact hc.steps a ⟨d,4,K,hK,he,hp⟩

end Scaling.Equator.Window.Ramp.Budget

namespace Stress.Fixed.Construction.Displacement

/-- The endpoint of the temperature band gives an all-radius magnetic
bound before any cluster law is selected. -/
theorem NineStep.single_of_twist (hs : NineStep hν) (ht : Current.BoundedTwist) :
    Report.SingleBox ν := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Scaling.Thermal.Length.Remote.growth ht
  apply hs.single_of_regular hη (inv_pos.mpr hc)
  rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  exact hg.regular hc

theorem single_of_plans (ht : Current.BoundedTwist)
    (hp : ∀ C : ℝ, 0 < C → ∃ (d : Ramp.Rate) (K : ℝ), 0 ≤ K ∧ C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ 9 →
        Ramp.Budget.Plans hν 3 4 K d c r (B.biUnion rect)) : Report.SingleBox ν :=
  NineStep.single_of_twist (hν := hν) (Ramp.Budget.steps_of_twist ht hp) ht

end Stress.Fixed.Construction.Displacement
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar
end
