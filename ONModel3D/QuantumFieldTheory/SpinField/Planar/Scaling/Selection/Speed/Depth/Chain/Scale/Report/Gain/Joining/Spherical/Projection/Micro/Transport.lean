module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Push

/-! The input and the repriced copy are compared by bounded
measurable tests on local graphs. Only plain words occur in the
comparison. The copy need not be obtained by a bounded operator
on all input measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)

namespace Micro

variable {κ : Type} {F : Frame κ} {u s : ℝ}

def tariff (F : Frame κ) (C ε : ℝ) (w : Family) :=
  C^w.1 * exp (ε * Slot.size F w)

def copy (C ε : ℝ) (w : Local F u) : Mass F u :=
  tariff F C ε w.val • N.dirac w

def Paired (η : Wide) (hp : 0 ≤ F.protect) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ l : ℤ, a.val = F.period^l) (C ε δ : ℝ)
    (x y : Mass F u) : Prop :=
  ∀ L R : Table.Map (Local F u), (∀ w : Local F u, ∀ hw : Plain w.val,
    N.eval _ (point η w) L =
      N.eval _ (((s/a.val)^δ)^w.val.1 • copy C ε (small hp w hs a ha ht hw)) R) →
    N.eval _ x L = N.eval _ y R

end Micro

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
