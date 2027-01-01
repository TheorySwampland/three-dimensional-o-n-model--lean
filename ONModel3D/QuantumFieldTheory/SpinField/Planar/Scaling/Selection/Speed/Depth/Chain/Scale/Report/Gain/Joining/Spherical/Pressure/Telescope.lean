module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Tower

/-! The three partition identities required by the tuning argument
are now available on the measured gas, including the last pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Filter Finset Real
open scoped Classical Topology

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ}

namespace Stack

variable (g : Stack V N R C L)

def tower : Tower V N R C L where
  count i := (g.layer i).count
  Z i := (g.layer i).Z
  P := g.P
  sign i := (g.layer i).sign
  T := g.T
  D := g.D
  regular i hi := by
    rw [T,D,dite_eq_left hi,dite_eq_left hi]
    exact (g.combine i hi).regular
  normalized i hi := by
    rw [T,dite_eq_left hi]
    exact (g.combine i hi).vanish (g.symmetric i hi)
  slope i hi := by
    rw [D,dite_eq_left hi]
    exact (g.combine i hi).slope (g.raw i hi) (g.linear i hi)
  symmetry i hi x hx := by
    rw [T,dite_eq_left hi]
    exact (g.combine i hi).symmetry (g.symmetric i hi) hx
  scalar i hi x hx := by
    rcases hi.eq_or_lt with rfl|he
    · rw [P,dite_eq_right (lt_irrefl _)]
      exact g.terminal.transfer hx
    rw [P,dite_eq_left he]
    exact (g.combine i he).scalar.scalar hx
  factor i hi x hx := by
    rw [P,T,dite_eq_left hi,dite_eq_left hi]
    exact (g.combine i hi).factor (g.compatible i hi) hx
  last x hx := by
    rw [P,dite_eq_right (lt_irrefl _)]
    exact g.terminal.last hx

end Stack

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
