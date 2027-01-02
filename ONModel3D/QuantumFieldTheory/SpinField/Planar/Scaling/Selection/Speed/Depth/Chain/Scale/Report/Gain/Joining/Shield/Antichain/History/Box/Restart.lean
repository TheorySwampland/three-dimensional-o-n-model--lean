module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Rectangle

/-! Use the prescribed central test in the real nominal rectangle and keep its exact value after the unobserved prefix. The initial frozen extension may be filled by the model pad. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Calibration.Parent (Length Entries)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Precision.Partition (Objects)
open Translation.Packet (packets empty_packet)
open Turn.Draw (Marked)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {κ B : Type} {F : Frame κ} {u v r H δ : ℝ} {m a j N : ℕ}
    {L : Experiment.Layout m} {A : Finset L.Index}
    {U V Y : Finset Site}

set_option maxHeartbeats 1200000

open Filter
open scoped Topology
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Report (vacuum)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Circuit.Exterior (Reading)
open Precision.Circuit.Board (pressure)
open Precision (Activity)
variable [Fintype B] (g : Scheme F u r H δ m a)
    (l : Length F u r δ) (η : Wide) (W : B → Slot.Mass F u)
    (Q : ∀ X, Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)
    (d : ℕ → ℕ → Entries B F (r*(1/2+δ)) r)
    (pad : B) (K : ℕ → Rules B m) (base : Word B m → Law B) (p : Law B)
    (τ : ℝ) (D : ℕ → ℕ) (k M : ℕ) (q₁ K₀ : ℝ)
local notation "C" => course g l η W Q d pad K base p τ D k M q₁ K₀
local notation "R₀" => (((width m:ℝ)^M)⁻¹)

variable {o : F.Tables} {K₃ q t : ℝ}
    (hQ : ∀ X, Reading η o Placement.empty (Q X))
    (hv : ∑ y, W y = vacuum F u η)
    (hq : 1 ≤ q) (hw : Activity.size W ≤ K₃)
    (ha : ∀ n i, i ≤ D n → Precision.Fast.On q (Precision.Circuit.labels H (boxes m (D n) k i))
      (d n i) (t*(((width m:ℝ)^M)⁻¹)^i)) (ht : 0 ≤ t)
    (hM : 0 < M) (hD : Tendsto D atTop atTop)

open Calibration
open Precision.Circuit.Transmit (Update)
open Letter.Period.Magnetic.Placement (loss)
open Reference
open Letter.Period.Magnetic.Recovery (reprice)
variable {γ : ℝ} (h : Slot.Room F u η γ)
    (b : Gap.Physical.Block F m u τ)
    (hu : ∀ n j, j < D n → Update g l h b (d n j) (d n (j+1)) W pad
      (K n j) base (boxes m (D n) k j) (boxes m (D n) k (j+1))
      (Q (boxes m (D n) k j)) (Q (boxes m (D n) k (j+1))) (o := o))

variable [Nonempty B] [MeasurableSpace B] {T : Translation.Tilt (Word B m)}
    {n : ℕ} {S : Finset Site}
local notation "R" => Experiment.reach m (D n) k
local notation "L₀" => charts T R n
variable (hn : n ≤ D n) (he : T.zone = box (Experiment.reach m (D n) k)) (i : ℕ)
    (e : ∀ z ∈ S, (i,z) ∈ (charts T (Experiment.reach m (D n) k) n).nodes) (f : Words B S → ℝ)

omit [Nonempty B] in
include hn he in
theorem single_covered : (C n).Covered (single e) (D n) :=
  Course.covered_boxes («C» := C n) hn he rfl (fun _ => rfl)

variable (hc : (course g l η W Q d pad K base p τ D k M q₁ K₀ n).Covered (single e) (D n))

include hu he in
theorem begin_single (hi : i ≤ D n) :
    (C n).history (single_node e) (testAt e f) hc (fun _ => pad) i i ∅
      ((C n).source (box R) (central (K n) (single_node e) (testAt e f)) /
        (C n).pressure)
      ((C n).quietValue (single_node e) (testAt e f) hc (fun _ => pad) i) := by
  have h₀ := (C n).restart (single_node e) (testAt e f) h b hc (fun _ => pad)
    (hu n) hi (fun _ hj => single_other e hj.ne)
  have hh := (C n).source_central (single_node e) (testAt e f)
    (interior_chart he.subset (single e)) (fun _ => pad)
  exact (congrArg (fun v => (C n).history (single_node e) (testAt e f) hc
    (fun _ => pad) i i ∅ (v/(C n).pressure)
    ((C n).quietValue (single_node e) (testAt e f) hc (fun _ => pad) i)) hh).mp h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end
