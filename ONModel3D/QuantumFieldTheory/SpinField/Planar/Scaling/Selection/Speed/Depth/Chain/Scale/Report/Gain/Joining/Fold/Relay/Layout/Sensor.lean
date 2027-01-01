module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Housed
import Mathlib.Tactic.Positivity

/-! Sample the real annular kernel in the common domain and retain
its exact localization and its microscopic housing estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Placed

open Critical Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open TreeJet.Layout (inner outer report inputs_sides)
open TreeJet.Entry (Single cost Output)
open scoped Classical

variable {A : Type} [Fintype A] {m N j d L r : ℕ} {p : Site}
    {K : Channel (width m) A} (h : Placed m N j d p) (hc : Meet.Mixing.Interior K)

set_option maxHeartbeats 1000000

include h hc

theorem annular :
    Single K j (TreeJet.Entry.cost N j) (domain m j)
      (↑(TreeJet.Layout.outer m (j^N) d p) \ ↑(TreeJet.Layout.inner m (j^N) d p)) (TreeJet.Layout.report m (j^N) d p) :=
  ⟨h.length,h.card,fun _ hx => h.window (inputs_sides hc hx).1,fun _ hx => inputs_sides hc hx⟩

theorem sensor :
    Single K j (TreeJet.Entry.cost N j) (domain m j) ↑(TreeJet.Layout.outer m (j^N) d p) (TreeJet.Layout.report m (j^N) d p) :=
  (h.annular hc).mono Set.sdiff_subset le_rfl

def sample : Kernel (↥(domain m j) → A) (Output A (TreeJet.Layout.report m (j^N) d p)) :=
  Entry.sample K _ (h.sensor hc).within

theorem housed (P : Recovery.Letter.Sensor A 0 L) (hr : 3*(width L*d) ≤ 4*r) :
    (h.sample hc).Housed P (center 0 L p) r :=
  Replace.housed P hc h.room ⟨by rw [dist_self]; positivity,hr⟩ (h.sensor hc).within

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Placed
end
