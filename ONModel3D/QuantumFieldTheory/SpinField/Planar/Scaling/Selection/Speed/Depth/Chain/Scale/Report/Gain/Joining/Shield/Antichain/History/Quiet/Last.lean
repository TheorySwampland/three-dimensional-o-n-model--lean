module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Visited

/-! The real empty history of a single-level test has a top representative with the original ordinary expectation and an explicit mass bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course

open Network Network.Flow Finset
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Letter.Period.Magnetic.Report (zone)
open Letter.Period.Magnetic.Packing (Grid)
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme)
open Precision.Circuit.Exterior (Reading)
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
    {U V Y Z M : Finset Site}

set_option maxHeartbeats 1200000

variable [Fintype B] (C : Course F B m a u r H δ)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
local notation "w₀" => r*(1/2+δ)

open Turn
open Precision.Circuit.Regroup (options)
open Precision.Circuit.Roster (retained pull)
open Precision.Circuit.Transmit (Scope target resize branch)
open Precision.Circuit.Board (available)
open Stress.Fixed.Construction.Mesh.Root

variable (hc : C.Covered A N)
    (D : Stock B F (r*(1/2+δ)) r L (C.area j) V)
    (hj : j < N) {p : Marked}
    (hp : p.1 ∈ packets H (Board.available H (C.area j) V))

variable (z : ↥L.nodes → B)

open Calibration
open Precision.Circuit.Transmit (Update)

variable {γ B₀ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hQ : ∀ X, Reading C.η o Letter.Period.Magnetic.Placement.empty (C.Q X))
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Precision.Circuit.Roster (coreSites)
open Shield.Terminal
local notation "J" => zone m C.width
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)
variable {R k : ℕ} (hm : 0 < m) (hb : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)) (hη : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1)
variable {S : Finset Site} (e : ∀ z ∈ S, (j,z) ∈ L.nodes)
    (ht : C.Covered (single e) N) (f : Words B S → ℝ)

include hj hm hb hη hl hu hQ in
theorem quiet_top (hr : S ⊆ box R) :
    ∃ Y, ∃ D' : Stock B F (w₀) r L (C.area N) Y,
      C.quietValue (single_node e) (testAt e f) ht z j =
        C.value (single_node e) (testAt e f) N D' ∧
      C.leading (single_node e) (testAt e f) D' = C.observed j f ∧
      mass D' ≤ growth m S.card R N * C.initialMass S.card := by
  let D₁ := Stock.origin (C.area j) F (w₀) r C.η z
  let D₂ := C.move ht D₁ hj (p := Draw.empty) (empty_packet ..)
  let V₂ := target m (parents (single e) j ∅) Draw.empty
  have he : V₂ = S.image (index 0 m) := by
    dsimp only [V₂]
    rw [Transmit.target_empty,parents,empty_union,sites_single]
  have hR : V₂ ⊆ box R := by
    rw [he]
    intro x hx
    exact Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp (smaller hm hr hx)).trans
      (Nat.cast_le.mpr (Nat.sub_le _ _)))
  have hk : V₂.card ≤ S.card := by rw [he]; exact card_image_le
  obtain ⟨Y,D',h₁,h₂,h₃⟩ := C.quiet_tail (single_node e) (testAt e f) ht D₂ h b hQ hu
    hm hb hη hl hj (fun x hx => Nat.lt_succ_of_le (single_height e x hx)) hR hk
  refine ⟨Y,D',(C.baseline_step (single_node e) (testAt e f) ht D₁ hj).trans h₁,
    h₂.trans ((C.capture_step (single_node e) (testAt e f) ht D₁ hj h b hQ hu).trans
      (C.first_capture e z f)),h₃.trans ?_⟩
  refine mul_le_mul (growth_le hb (Nat.sub_le _ _) _ _) ?_ (mass_nonneg _) (growth_nonneg ..)
  exact C.initial_mass hj z e ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
