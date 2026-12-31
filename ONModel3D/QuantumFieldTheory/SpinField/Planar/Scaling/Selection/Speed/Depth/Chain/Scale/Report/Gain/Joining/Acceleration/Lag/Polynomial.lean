module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Relation

/-! Moving an uncut family or moving its table after all
cuts are evaluated gives exactly the same polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Network.Flow.Slot (price price_pos scale shrinkBy Mass Local Room Placement)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (place measurable_place local_place place_price
  shift translate marks_shift)
open Calibration.High (Panel)
variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {p : Placement F u}
    {h : Room F u η γ} {a n : ℕ}

open Critical.Interaction (Kernel)
open Mobius.Table (Kit zoom stretch)
open Stress (magneticExtension)
open Stress.Insertion.Radial (Space)
variable [Fintype κ] {K : Kernel 2} {Δ q : ℝ} {k : Kit κ} {x : Mass F u}
    {T : Mobius.Table} {S : Local F u → Prop}

theorem table (c : Cut F u a) (hf : Fit F) (x : Local F u) :
    Graph.table K Δ k F (c.label x).val =
      zoom Δ c.z 1 ((Graph.unitStep F Δ ^ a) (Graph.table K Δ k F x.val)) := by
  have hl : Legal F.protect F.ratio.val (shrinkBy (scale F a) x.val).2 :=
    (legal_scale _ _).mpr x.property.1
  change Graph.table K Δ k F (Letter.Period.Magnetic.Placement.translate c.z
    (shrinkBy (scale F a) x.val)) = _
  rw [Graph.displace hf hl,Graph.dilation hf x.property.1,Graph.unit_eq,
    Slot.scale_val,inv_pow]

theorem related (c : Cut F u a) (h : Room F u η γ) (hx : Graph.Related K Δ k q η S x T) :
    Graph.Related K Δ k q η (fun _ => True) (c.push h x)
      (zoom Δ c.z 1 ((Graph.unitStep F Δ ^ a) T)) := by
  induction hx with
  | atom x _ =>
    rw [c.atom,← table c h.fit x]
    exact .atom _ trivial
  | zero => rw [map_zero,map_zero,map_zero]; exact .zero
  | add _ _ hi hj => rw [map_add,map_add,map_add]; exact hi.add hj
  | smul d _ hi => rw [map_smul,map_smul,map_smul]; exact .smul d hi


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
