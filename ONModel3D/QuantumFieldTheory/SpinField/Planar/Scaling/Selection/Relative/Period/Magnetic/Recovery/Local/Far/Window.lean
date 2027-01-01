module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Far.Layout


/-! Use the common moving insertion window for the rescaled outer band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far

open MeasureTheory Network Network.Flow Filter
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open Grid (edge band)
open scoped Classical Topology

variable {κ : Type} {F : Network.Flow.Frame κ} {u : ℝ} {m : ℕ} {a b : Spacing}
    {D : Finset Site}



namespace Halo

variable (H : Halo F u b m) (hb : b.val ≤ 1)
    (hu : u < 1/2) (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, b.val = F.period^p) (hr : ∃ p : ℤ, a.val = F.period^p)

def window (hb : b.val ≤ 1) (hu : u < 1/2) (ha : a.val ≤ 1)
    (hp : ∃ p : ℤ, b.val = F.period^p) (hr : ∃ p : ℤ, a.val = F.period^p) :
    Window F u u 1 (zone F m) a where
  zoom := H.zoom
  period := H.period hp
  center _ := 0
  scale _ := H.inner
  layout := H.layout hb hu ha hp hr
  head _ := rfl
  tail _ _ := rfl
  aperture _ := rfl
  fixed _ _ := rfl
  measurable := Grid.measurable_band _ _ _
  finite := (measure_mono (Set.sdiff_subset :
    zone F m ⊆ cube (edge m * F.ratio.val^(0+1:ℕ)))).trans_lt measure_ball_lt_top

theorem window_open (x : zone F m) :
    Full.Open ((H.window hb hu ha hp hr).layout x) (Fin.succ 0) :=
  H.opened hb hu ha hp hr x

end Halo

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Far
end
