module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Test

/-! Begin the uniform estimate using the finite observed set. Both the ordinary-letter cost and the initial covering volume are independent of the observation height. -/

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

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision (Activity)
open Precision.Raise (shrinkCost)
open Precision.Circuit.Roster (coreSites)
open Shield.Terminal
local notation "J" => zone m C.width
local notation "W" => (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)

open Acceleration.Register (size)
open Real (exp log)
open Translation.Packet (mem_packets)
open Coarse (enlarged weighted)
open Join (Linked)
local notation "X₀" => Join.held A j V
local notation "Y₀" => target m (parents A j V) p
local notation "I₀" => Join.requested (zone m C.width) A (j+1) (target m (parents A j V) p)
local notation "s₀" => size (Sigma.fst p)
local notation "D₁" => Course.move C hc D hj (p:=p) hp
variable {k₁ : ℝ}

open Calibration
open Precision.Circuit.Transmit (Update)
open Letter.Period.Magnetic.Report (vacuum)
variable {γ : ℝ} {o : F.Tables} (h : Slot.Room F u C.η γ)
    (b : Gap.Physical.Block F m u C.width)
    (hQ : ∀ X, Reading C.η o Letter.Period.Magnetic.Placement.empty (C.Q X))
    (hv : ∑ y, C.W y = vacuum F u C.η)
    (hu : ∀ j < N, Update C.scheme C.length h b (C.d j) (C.d (j+1)) C.W C.pad
      (C.kernel j) C.base (C.area j) (C.area (j+1)) (C.Q (C.area j))
      (C.Q (C.area (j+1))) (o := o))
variable {k : ℕ} {Z₀ : ℝ}
variable (hb : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)) (he : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1) (hk : 4*log (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ) ≤ k₁)
    (hf : C.Funded A N k₁)
    (hat : p ∈ Draw.attached m H (C.pieces j) (parents A j V))

variable {S : Finset Site} {R i : ℕ} (e : ∀ y ∈ S, (i,y) ∈ L.nodes)
    (hA : C.Covered (single e) N) (hf₀ : C.Funded (single e) N k₁)
    (f : Words B S → ℝ)
local notation "g₀" => testAt e f
local notation "Z₁" => Course.starting C R (Finset.card S)

include hb he hl hk hf₀ in
theorem initial_control (hs : S ⊆ box R)
    (hi : i < N) (p : Marked)
    (ha₀ : p ∈ Draw.attached m H (C.pieces i) (parents (single e) i ∅))
    (hp₀ : p.1 ∈ packets H (Board.available H (C.area i) ∅)) :
    C.StableBound (single_node e) g₀
      (C.move hA (Stock.origin (C.area i) F (w₀) r C.η z) hi (p:=p) hp₀) k Z₁ := by
  have h₀ : Join.held (single e) i ∅ ⊆ box R := by
    rw [Join.held,sites_single,empty_union]
    exact hs
  have h₁ := C.first_charge (p:=p) hi z hb he hl hk e hA hf₀ hp₀ hs
  refine ⟨enlarged m (box R) p,next_contained h₀,
    Coarse.enlarge_linked C.scheme.geometry (Coarse.linked_box C.scheme.geometry.one R)
      h₀ ha₀ (mem_packets.mp hp₀).2,?_,Or.inl h₁⟩
  exact h₁.trans (le_mul_of_one_le_left (C.starting_nonneg ..)
    (one_le_pow₀ (one_le_two.trans hb)))

def Successors (k R : ℕ) :=
  ∀ hj : j < N, ∀ p : Marked,
    p ∈ Draw.attached m H (C.pieces j) (parents (single e) j V) →
    ∀ hp : p.1 ∈ packets H (Board.available H (C.area j) V),
      C.StableBound (single_node e) g₀ (C.move hA D hj (p:=p) hp) k
        (C.starting R S.card)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
