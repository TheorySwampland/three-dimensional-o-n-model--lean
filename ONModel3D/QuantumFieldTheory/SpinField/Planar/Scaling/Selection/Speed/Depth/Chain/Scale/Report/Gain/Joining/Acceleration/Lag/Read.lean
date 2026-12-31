module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Sample

/-! Two realizations of the same finite polynomial have
the same low reading. Only their difference needs to be paired
with a state, even if a translated magnetic leg meets zero. -/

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

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {m : Panel h p (Space (magneticExtension K) Δ) U}
    (v : Graph.Model m k)
include v

theorem same {y : Mass F u} (hx : Graph.Related K Δ k m.a η (fun _ => True) x T)
    (hy : Graph.Related K Δ k m.a η (fun _ => True) y T) : m.Q x = m.Q y := by
  have hu := hx.add (Graph.Related.smul (-1) hy)
  rw [neg_one_smul,neg_one_smul,add_neg_cancel] at hu
  have he := v.evaluate hu (.inside (Submodule.zero_mem _))
  rw [map_zero,map_zero,map_add,map_neg,← sub_eq_add_neg,sub_eq_zero] at he
  exact he

theorem read (c : Cut F u a) (hz : ‖c.z‖ ≤ 1/6) (hn : a+n ≠ 0)
    (hx : Graph.Related K Δ k m.a η S x T) :
    m.Q (c.push h (m.lift n x)) = m.Q (Shift.move c.z (m.lift (a+n) x)) := by
  have hu := related c h (v.restore hx n)
  have he := v.restore_shift hx hn hz
  rw [pow_add,mul_apply_eq_comp] at he
  exact same v hu he

theorem column (c : Cut F u a) (hz : ‖c.z‖ ≤ 1/6) (hn : a+n ≠ 0) (x : U) :
    m.Q (c.push h (m.lift n (m.S x))) = m.Q (Shift.move c.z (m.lift (a+n) (m.S x))) :=
  read v c hz hn (Graph.related_column p v.prints h.fit (m.embed x))


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Lag
end
