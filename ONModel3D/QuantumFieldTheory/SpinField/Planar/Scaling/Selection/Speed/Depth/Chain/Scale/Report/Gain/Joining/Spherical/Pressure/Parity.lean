module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Component

/-! Every admitted component is nonempty. Vanishing labels at the
origin and componentwise parity therefore give the corresponding
properties of the complete nonlinear transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

namespace Combine

variable (c : Combine g h R C L)

structure Symmetric : Prop where
  vanish : ∀ i ∈ c.r.domain, c.label 0 i = 0
  commute : ∀ t ∈ c.factors, ∀ x, ‖x‖ ≤ R+R →
    h.sign (c.product t x) = c.product t (g.sign x)

theorem vanish (hc : c.Symmetric) : c.transfer 0 = 0 := by
  rw [c.expand]
  refine sum_eq_zero fun t ht => ?_
  have hh := mem_filter.mp (mem_filter.mp ht).1
  obtain ⟨i,hi⟩ := hh.2.1
  rw [product,map_zero,prod_eq_zero hi (hc.vanish _ (mem_powerset.mp hh.1 hi)),map_zero,map_zero]

theorem symmetry (hc : c.Symmetric) {x : V} (hx : ‖x‖ ≤ R+R) :
    h.sign (c.transfer x) = c.transfer (g.sign x) := by
  rw [c.expand,c.expand,map_sum]
  exact sum_congr rfl fun t ht => hc.commute t ht _ hx

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
