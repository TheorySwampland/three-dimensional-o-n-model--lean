module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Rates
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One choice of parameters gives the raw rectangular comparisons
and the moving-shell average on the same critical free state. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open StatisticalMechanics Filter NonGaussian Budget.Trial
open Stress.Fixed.Construction.Displacement

variable {ν : Channel.State}

namespace Origin

variable (o : Origin ν)

theorem ready :
    o.a.raw o.growth.free o.C o.d ∧ o.a.finite ν o.C o.d o.l ∧
      ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α := by
  obtain ⟨K,H,hK,hH,h₁,h₂⟩ := Wired.rates_of_growth o.growth
  exact o.budgets_of_collar
    (Smoothing.Mirror.estimates o.growth Current.bounded_twist hK hH.le h₁ h₂)

theorem raw : o.a.raw o.growth.free o.C o.d :=
  o.ready.1

theorem finite : o.a.finite ν o.C o.d o.l :=
  o.ready.2.1

theorem shell : ∀ U : ℝ, 1 ≤ U → o.a.shell ν o.C U o.d.α :=
  o.ready.2.2

end Origin

theorem plans_free (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) (C : ℝ) :
    ∃ d : Rate, C ≤ d.C ∧
      ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ B : Finset (Site × Site), B.card ≤ m →
        Budget.Plans hν 3 4 2 d c r (B.biUnion Report.Layer.rect) := by
  obtain ⟨o,_,hc,_⟩ := Origin.choose hν zero_lt_one C 2
  obtain ⟨d,hd,hp⟩ := o.plans o.raw m
  exact ⟨d,hc.trans hd,hp⟩

theorem reports (hν : IsFreeBoundaryState betaChi ν) :
    PanelStep hν ∧ Report.Layer.Ramp ν ∧ Average ν := by
  obtain ⟨o,_,_,_⟩ := Origin.choose hν zero_lt_one 1 2
  exact ⟨o.panel o.raw,o.ramp o.raw,o.average o.finite o.shell⟩

theorem panel_free (hν : IsFreeBoundaryState betaChi ν) : PanelStep hν :=
  (reports hν).1

theorem ramp_free (hν : IsFreeBoundaryState betaChi ν) : Report.Layer.Ramp ν :=
  (reports hν).2.1

theorem average_free (hν : IsFreeBoundaryState betaChi ν) : Average ν :=
  (reports hν).2.2

theorem nine_free (hν : IsFreeBoundaryState betaChi ν) : NineStep hν :=
  (panel_free hν).nine

theorem single_free (hν : IsFreeBoundaryState betaChi ν) : Report.SingleBox ν :=
  (nine_free hν).single_of_twist Current.bounded_twist

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
