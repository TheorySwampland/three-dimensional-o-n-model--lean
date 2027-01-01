module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.SingletonRead

/-! Read the physical derivative by summing the original full
component values over singleton labels only. -/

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

open Fusion (Direct component)

variable {c} (b : c.Raw)
    (ha : ∀ i ∈ g.S, ∀ x (u : ℂ), b.atom (.inl i) (u • x) = u • b.atom (.inl i) x)
include b ha

theorem single_apply (i : Finset g.X) (x : V) :
    c.single i x = ∑ t ∈ c.factors with c.Single t i, c.product t x := by
  rw [single,_root_.sum_apply]
  refine sum_congr rfl fun t ht => ?_
  change c.π (fderiv ℂ (c.term t) 0 (c.scalar.ι x)) = c.π (c.term t (c.scalar.ι x))
  rw [term_single b ha (mem_filter.mp ht).1 (mem_filter.mp ht).2]

theorem derivative_apply (x : V) :
    c.derivative 0 x = ∑ i ∈ g.S, ∑ t ∈ c.factors with c.Single t i, c.product t x := by
  rw [c.apply_zero b]
  exact sum_congr rfl fun i _ => single_apply b ha i x

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
