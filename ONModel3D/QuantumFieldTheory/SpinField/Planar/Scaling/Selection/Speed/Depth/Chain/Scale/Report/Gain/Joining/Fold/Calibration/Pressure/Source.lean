module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Pressure.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Reference

/-! With no initial marked word, a packet contributes exactly one stacked reading of the original labelled entries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board

open Finset Network Network.Flow Acceleration
open Support (Space Fiber Layout)
open Letter.Period.Magnetic
open Initial (Tested)
open Exterior (Reading Separate product_separate)
open Register (Packet support)
open Cluster (Scheme site)
open Translation.Reversal.Direct
open Function (update)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ}
    {D : Finset (Finset Site)} (g : Scheme F u r H δ m n)
    (η : Wide) (h : Packet H D)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

local notation "v₀" => r*(1/2+δ)
open Calibration.Parent (Length Entries)
open Translation.Reversal
open Translation.Packet (packets mem_packets)
open Shield.Final.Frozen (Row)
open Roster (Words)

variable {A : Type} [Fintype A]
    (l : Length F u r δ) (d : Entries A F (r*(1/2+δ)) r)
    (W : A → Slot.Mass F u) (pad : A)
    {V : Finset Site} {o : F.Tables} {v : Stack.Tape}
    {T : Space F (r*(1/2+δ)) r V →L[ℝ] ℝ}
    (x : Row F u r)

local notation "f₀" => Flow.value F.cost F.period_pos o η.width
local notation "start₀" => start A F (v₀) r η

include pad in
theorem start_packet (hv : Stack.Matches F η v f₀) (ht : Reading η o Placement.empty T)
    (hw : ∑ a, W a = Report.vacuum F u η)
    (hx : ∀ X ∈ labels H V, Bundle.extend F r g.room X (∑ a, d X a) = x X)
    (hd : D ∈ packets H (available H V ∅)) :
    Stack.read g η (mem_packets.mp hd).2 v x =
      part g l η (empty_subset V) start₀ d W T (fun _ => 1) hd := by
  let i := active_room g (active_away hd)
  let j := ready g l (empty_subset V) hd
  let Q := i.restrictRight η (j.restrictLeft η T)
  have hQ : Reading η o Placement.empty Q :=
    right_input η i (j.restrict_left η T ht)
  let hD := (mem_packets.mp hd).2
  let _ : Unique (Words A ∅) :=
    ⟨⟨fun y => (notMem_empty _ y.property).elim⟩,
      fun _ => funext fun y => (notMem_empty _ y.property).elim⟩
  rw [Prune.Terminal.collapse g l η (empty_subset V) hd d W T pad hw,Fintype.sum_unique]
  simp only [mul_one]
  change Stack.read g η hD v x = ∑ a, Q (Raise.active g η hD d a)
  rw [← map_sum,Raise.active_total,← lifted_read g η hD hv hQ,Stack.read]
  exact congrArg (Stack.value g η hD v) (funext fun k =>
    (hx _ (mem_filter.mp ((mem_packets.mp hd).1 (hD.enumerate k).property)).1).symm)

include pad in
theorem start_total (hv : Stack.Matches F η v f₀) (ht : Reading η o Placement.empty T)
    (hw : ∑ a, W a = Report.vacuum F u η)
    (hx : ∀ X ∈ labels H V, Bundle.extend F r g.room X (∑ a, d X a) = x X)
    {t : ℂ} {S : ℂ → Finset Site → ℂ}
    (hs : ∀ P, ∀ hP : Packet H P, S t (Register.support P) = ↑(Stack.read g η hP v x)) :
    Normalize.total V S t =
      ↑(read g l η (empty_subset V) start₀ d W T (fun _ => 1)) := by
  rw [Normalize.total,read,Complex.ofReal_sum]
  refine Origin.packet_sum g.geometry.positive.le V _ _ fun P => ?_
  exact (hs _ (mem_packets.mp P.property).2).trans
    (congrArg Complex.ofReal (start_packet g η l d W pad x hv ht hw hx P.property))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Board
end
