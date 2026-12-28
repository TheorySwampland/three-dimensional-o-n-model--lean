module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Arm.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Tagged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Vertical

/-!
# First moment of the even prediction loss

On any translated local free cube the Hellinger loss of the inner
window, after identifying simultaneous spin reversal, decays with
a power strictly above two. The only analytic input is a uniform
bound on the standard cylinder twist.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics PhaseDiagram

theorem estimate : Arm.Estimate :=
  Recovery.estimate fun δ hδ hu =>
    Tagged.bound (Arm.normalize (Project.project hδ hu (weighed δ)))

theorem first (ht : Current.BoundedTwist) :
    ∃ β C : ℝ, 2 < β ∧ β < 3 ∧ 1 ≤ C ∧
      ∀ (o x : Site) (r n : ℕ), 1 ≤ r → 2*r ≤ n → x ∈ move o (box n) →
        (∫ σ, Relay.Distance.square.field (Spatial.reference n o) r n o x σ
          ∂(Spatial.reference n o).toMeasure) ≤ C * ((r:ℝ)/n)^β := by
  obtain ⟨γ,C,K,hγ,hC,hK,h⟩ := Arm.physical ht estimate
  exact Clock.first ht hγ hC hK h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
