module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Footprint.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Joint

/-! The local and spherical outputs are images of the very
same repriced packet. Thus every pair of tested observables
which agree on narrowed words agrees on these outputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open QFTInfra.Foundation (Point radius)
open Atlas (Space)
open MeasureTheory Set Metric
open scoped ENNReal

namespace Footprint

open Network Network.Flow Letter.Period.Magnetic
open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Mixed (Graph)

variable {κ : Type} {F F' : Frame κ} {u s K C ε : ℝ}
    {v : Space} {ρ a : Spacing} {M : Model F}

variable {δ l : ℝ} {η θ : Wide}

def Coupled (M : Model F) (z : Anchor v) (ρ : Spacing) (η : Wide)
    (hp : 0 ≤ F'.protect) (hs : s ≤ 1) (a : Spacing)
    (ha : a.val ≤ s) (ht : ∃ j : ℤ, a.val = F'.period^j)
    (l : ℝ) (x : Slot.Mass F' u) (Y : N Graph) : Prop :=
  ∀ L : Table.Map (Slot.Local F' u), ∀ T : Table.Map Graph,
    (∀ w : Slot.Local F' u, ∀ hw : Plain w.val,
      N.eval _ (Slot.point η (Micro.small hp w hs a ha ht hw)) L =
        N.eval _ (M.raw l (realize z ρ (Micro.shrink s a w.val))) T) →
    N.eval _ x L = N.eval _ Y T

namespace Mount

variable (e : Mount M F' u s a C θ.val l ρ) (z : Anchor v)
    {hp : 0 ≤ F'.protect} {hs : s ≤ 1} {ha : a.val ≤ s} {ht : ∃ j : ℤ, a.val = F'.period^j}
    {x y : Slot.Mass F' u}

theorem coupled (hy : Micro.Paired η hp hs a ha ht C θ.val δ x y)
    (hc : F'.cost ≤ C) (hθ : η.val ≤ θ.val) :
    Coupled M z ρ η hp hs a ha ht l (Micro.reweight hc hθ y) (e.offer z y) := by
  intro L T h
  obtain ⟨P,hP⟩ := send_test (u := u) (s := l) (ρ := ρ) z e.price T
  change _ = N.eval _ (send z u l ρ e.price y) T
  rw [hP]
  refine hy.compatible hc hθ L P fun w hw => ?_
  rw [← hP]
  change _ = N.eval _ (e.offer z _) T
  rw [e.copy z hp hs ha ht w hw]
  exact h w hw

end Mount

end Footprint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
