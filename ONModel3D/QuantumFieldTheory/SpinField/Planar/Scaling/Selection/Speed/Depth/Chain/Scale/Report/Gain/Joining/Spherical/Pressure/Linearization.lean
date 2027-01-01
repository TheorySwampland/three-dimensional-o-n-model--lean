module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.FirstOrder
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Compress the differential after dropping nonlinear connected
terms. A bound for this linear sum controls the actual zero slope. -/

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

def first : V →L[ℝ] W :=
  ∑ t ∈ c.factors with c.DirectTerm t, Cauchy.compress c.scalar.ι c.π (fderiv ℂ (c.term t) 0)

theorem first_eq (b : c.Raw) : c.derivative 0 = c.first := by
  have hf : fderiv ℂ c.packet 0 = ∑ t ∈ c.factors, fderiv ℂ (c.term t) 0 := by
    rw [funext c.terms]
    exact fderiv_fun_sum (A := c.term) fun t ht => (c.term_analytic ht).differentiableAt
  rw [derivative,map_zero,hf,map_sum,first]
  symm
  refine sum_filter_of_ne fun t ht hn => ?_
  by_contra hd
  exact hn (by rw [c.first_zero b ht hd,map_zero])

theorem slope (b : c.Raw) (hh : ‖c.first‖ ≤ L-1) : ‖c.derivative 0‖ ≤ L-1 :=
  by rw [c.first_eq b]; exact hh

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
