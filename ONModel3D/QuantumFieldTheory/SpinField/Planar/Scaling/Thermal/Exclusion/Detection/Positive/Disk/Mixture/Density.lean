module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Product

/-! The conditional likelihood on the observed plane is an
actual density. Its integral over any plane event recovers the
critical Gibbs probability of that event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

def density : Angle → ℝ :=
  (redrawn S)[fun σ => (vacuum.rnDeriv (redrawn S) σ).toReal | observed 2 (plane 0)]

theorem density_measurable : Measurable[observed 2 (plane 0)] (density S) :=
  stronglyMeasurable_condExp.measurable

theorem density_nonneg : 0 ≤ᵐ[redrawn S] density S :=
  condExp_nonneg (.of_forall fun _ => ENNReal.toReal_nonneg)

theorem density_integrable : Integrable (density S) (redrawn S) :=
  integrable_condExp

theorem density_mass {s : Set Angle} (hs : MeasurableSet[observed 2 (plane 0)] s) :
    (∫ σ in s, density S σ ∂redrawn S) = vacuum.real s := by
  have hi : Integrable (fun σ => (vacuum.rnDeriv (redrawn S) σ).toReal) (redrawn S) := by
    fun_prop
  rw [density,setIntegral_condExp (observed_le _ _) hi hs]
  exact Measure.setIntegral_toReal_rnDeriv (equivalent S).1 s

theorem density_total : (∫ σ, density S σ ∂redrawn S) = 1 := by
  simpa only [Measure.restrict_univ,probReal_univ] using
    density_mass S (s := Set.univ) MeasurableSet.univ

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
