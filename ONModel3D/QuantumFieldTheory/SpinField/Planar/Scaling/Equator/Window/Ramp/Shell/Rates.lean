module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The full lattice and the moving shell use the same
large-separation estimates. Both wired modes are controlled by
the same critical growth estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open StatisticalMechanics NonGaussian
open Budget.Trial
open Stress.Fixed.Construction.Displacement

variable {ν : Channel.State} {H : ℝ}

theorem Origin.budgets_of_rates (o : Origin ν) (hH : 0 ≤ H)
    (h₂ : ∀ (c : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.SecondRate ν c l d H)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Relay.Collar.Estimates ν p A B) :
    o.a.raw o.growth.free o.C o.d ∧ o.a.finite ν o.C o.d o.l ∧
      ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α := by
  obtain ⟨K,hK,h₁⟩ := Wired.first_of_twist o.growth Current.bounded_twist
  exact o.budgets fun U _ => Budget.Plan.regular_of_rates o.growth o.calibration
    Current.bounded_twist o.mesh hK hH h₁ h₂ he U

theorem reports_of_rates (hν : IsFreeBoundaryState betaChi ν) (hH : 0 ≤ H)
    (h₂ : ∀ (c : Site) (l d : ℕ), 1 ≤ l → l ≤ d → Relay.SecondRate ν c l d H)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Relay.Collar.Estimates ν p A B) :
    PanelStep hν ∧ Report.Layer.Ramp ν ∧ Average ν := by
  obtain ⟨o,_,_,_⟩ := Origin.choose hν zero_lt_one 1 2
  obtain ⟨ha,hf,hs⟩ := o.budgets_of_rates hH h₂ he
  exact ⟨o.panel ha,o.ramp ha,o.average hf hs⟩

theorem Origin.budgets_of_collar (o : Origin ν)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Relay.Collar.Estimates ν p A B) :
    o.a.raw o.growth.free o.C o.d ∧ o.a.finite ν o.C o.d o.l ∧
      ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α := by
  obtain ⟨H,hH,h₂⟩ := Wired.Pair.uniform o.growth
  exact o.budgets_of_rates hH.le h₂ he

theorem reports_of_collar (hν : IsFreeBoundaryState betaChi ν)
    (he : ∀ p : ℕ, Even p → p ≠ 0 → ∃ A B : ℝ, Relay.Collar.Estimates ν p A B) :
    PanelStep hν ∧ Report.Layer.Ramp ν ∧ Average ν := by
  obtain ⟨H,hH,h₂⟩ := Wired.Pair.free hν
  exact reports_of_rates hν hH.le h₂ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
