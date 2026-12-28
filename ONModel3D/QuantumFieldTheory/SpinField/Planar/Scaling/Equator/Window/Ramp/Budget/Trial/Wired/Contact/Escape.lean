module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Measurable

/-! The remaining arm after first contact with an intact set. Both
the entrance measure and the remaining couplings here are physical.
No auxiliary field is used to sample the prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact

open NonGaussian.Bridge Thermal.Length.Arrival
open Thermal.Length.Weak (response_eq_fixed)
open Thermal.Ring (identify)
open Thermal.Ring.Patch (fixed oneRoot)
open Chain.Signed (environment)
open StatisticalMechanics.PhaseDiagram
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (H W : Finset V) (v : V)

def escape : ℝ≥0∞ :=
  enter g 1 v (· ∈ H) (fun j q => ENNReal.ofReal (fixed (environment g q) j W))

theorem arm_continuous :
    Continuous (fun q => fixed (environment g q) v W) := by
  let G := identify g (oneRoot W)
  let p := XY.evaluation (oneRoot W v) / XY.evaluation none
  simp_rw [← response_eq_fixed, response_one]
  exact (StatisticalMechanics.FixedCenter.Four.Word.continuous_fourier G.charge p).comp
    (continuous_pi (g.continuous_weaken))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact
end
