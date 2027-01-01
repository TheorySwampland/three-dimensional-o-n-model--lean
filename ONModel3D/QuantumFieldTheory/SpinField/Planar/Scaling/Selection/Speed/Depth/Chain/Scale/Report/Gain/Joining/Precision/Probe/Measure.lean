module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Ordinary

/-! An exterior polynomial read at the magnetic prices of its own admissible layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Network Network.Flow Finset Critical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Initial (Tested)
open Slot (Mass ValidLocal price price_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ}
    (hA : 1 ≤ F.protect) (hu : u < 1/2) (hvu : v ≤ u) (hv : v < 1/2)
    (θ : Wide) (o : F.Tables)
open Letter.Period.Magnetic.Initial (Layout Good Polynomial Reads)
open Letter.Period.Magnetic.Initial.Window (encoded integrate block compact)
open Letter.Period.Magnetic.Initial.Place (Valid)
open QFTInfra.Foundation (Point Config)
open Metric (closedBall)
variable {q d : ℝ} (g : Layout F u q) (p : Polynomial q)
    {K : Interaction.Kernel 2}

def Separate (v : ℝ) := ∀ j, ∀ y ∈ tsupport ⇑(p.test j),
  v + F.protect * g.fraction ≤ ‖y‖

theorem clear (hs : Separate g p v) {x : Config 2 p.n} (hx : Good q x)
    (hn : ∀ i, p.test (p.color i) (x i) ≠ 0) :
    Clear F v (g.diagram p.color x).val := by
  rw [g.diagram_val _ hx]
  intro i
  change v + F.protect * (g.unitAt x i).val ≤ ‖x i‖
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (g.le_fraction hx i)
    (zero_le_one.trans g.protect)) _).trans (hs _ _ (subset_tsupport _ (hn i)))

include hv in
theorem emits (ho : Ordinary θ o K d) (hw : Letter.Period.Magnetic.Initial.Admissible F θ d)
    (hs : Separate g p v) :
    Visit.Emits θ (reading g.protect g.small hvu θ o (p.mass g hw)) d K (Letter.Period.Magnetic.Initial.Window.block p) := by
  intro w h
  rw [reading_eq]
  refine evaluate θ g p hw _ _ fun x hx hn => ?_
  rw [atom g.protect g.small hvu hv θ o (clear g p hs hx hn)]
  exact join_ordinary hv θ o g p ho x hx (clear g p hs hx hn) w h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
