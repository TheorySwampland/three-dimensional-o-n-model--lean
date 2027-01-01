module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Combine

/-! Define the real derivative by compressing the complex one.
The absolute expansion supplies the full second derivative bounds. -/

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

def label (z : c.scalar.E) (j : c.J) := c.K j (c.p j z)

def packet (z : c.scalar.E) : c.F := c.r.decode c.Y (c.label z)

def transfer (x : V) : W := c.π (c.packet (c.scalar.ι x))

def derivative (x : V) : V →L[ℝ] W :=
  Cauchy.compress c.scalar.ι c.π (fderiv ℂ c.packet (c.scalar.ι x))

theorem linear : c.r.Decoded c.K c.Y :=
  c.r.decoded c.priced

theorem cost (z : c.scalar.E) (hz : ‖z‖ ≤ 5*R) :
    Nonempty (c.r.Ledger (Fusion.projected id c.sizing.parent) c.sizing.far
      (Fusion.degree c.scalar.d) c.sizing.l c.Y (c.label z) c.B) :=
  c.sizing.ledger (p := fun j => c.p j z) (c.scalar.small z hz) c.scalar.separate (c.initial z hz) c.priced

theorem regular : Regular c.transfer c.derivative R C :=
  Target.increase
    (c.r.regular c.linear c.site c.scalar.radius c.sizing.lower c.analytic c.cost
      c.scalar.ι c.π c.scalar.contract c.contract) c.smooth

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
