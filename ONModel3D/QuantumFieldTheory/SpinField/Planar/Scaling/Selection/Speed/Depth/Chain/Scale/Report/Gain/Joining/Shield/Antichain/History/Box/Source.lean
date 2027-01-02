module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Box.Course
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Restart

/-! Relate the original vacuum at the first row of the actual board to its top pressure. The same positive envelope pays for every transfer from the first nonempty observation onward. -/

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

include hu in
theorem initial_pressure (n : ℕ) :
    (C n).source ((C n).area 0) (fun _ => 1) = (C n).pressure := by
  refine ((C n).final_pressure h b
    (fun _ hi => child_mem_iff (m:=m) (k:=k) hi) (hu n)).trans ?_
  exact (last_pressure g l η W Q d pad K base p τ D k M q₁ K₀ n).symm

theorem connected (n i : ℕ) (X : Finset Site) (hx : X ∈ (C n).pieces i) :
    Precision.Count.Connected H X := (mem_filter.mp hx).2

variable {Z : ℝ} (n : ℕ) (e : (course g l η W Q d pad K base p τ D k M q₁ K₀ n).Covered A (D n))
    (hA : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (f : (↥A → B) → ℝ) (z : ↥L.nodes → B)

include hu in
theorem paid (hq₁ : 0 < q₁) (hK : 0 < K₀)
    (hv : ∀ V E, (C n).Visited e z j (D n) V E → |(C n).value hA f (D n) E| ≤ Z) :
    Carried A H (C n).pieces (envelope m M q₁ K₀) (D n) Z ((C n).history hA f e z j) :=
  (C n).carried hA f e z j h b (hu n) (fun _ _ => envelope_pos hq₁ hK) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Box
end
