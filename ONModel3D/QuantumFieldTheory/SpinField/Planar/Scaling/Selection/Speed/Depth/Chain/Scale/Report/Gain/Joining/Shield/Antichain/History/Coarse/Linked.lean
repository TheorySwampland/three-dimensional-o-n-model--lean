module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Carry

/-! Charge only the given connected cover of the observed sites. The cover need not lie in the finite update window. -/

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

variable (hb : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ)) (he : C.η.val ≤ 1/10)
    (hl : Letter.Period.Magnetic.Placement.loss F C.η.val ≤ 1)
    (hk : 4*log (Stress.Fixed.Construction.Mesh.Root.Block.width m:ℝ) ≤ k₁) (hf : C.Funded A N k₁)

def coverCharge (U : Finset Site) (n : ℕ) (x : ℝ) :=
  W^26 * weighted m U x * (max 1 C.slotPrice)^n

theorem cover_charge_nonneg (U : Finset Site) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ C.coverCharge U n x :=
  mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hx))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

def linkedPrice (U : Finset Site) (n : ℕ) :=
  C.coverCharge U n (Board.startSize F B (w₀) r C.η)

theorem linked_price_nonneg (U : Finset Site) (n : ℕ) : 0 ≤ C.linkedPrice U n := by
  apply C.cover_charge_nonneg
  rw [Board.startSize,Activity.size]
  exact sum_nonneg fun _ _ => norm_nonneg _

variable {S : Finset Site} (e : ∀ y ∈ S, (j,y) ∈ L.nodes)
    (ht : C.Covered (single e) N) (hf₀ : C.Funded (single e) N k₁)

include hb he hl hk hf₀ in
theorem linked_charge (hU : Linked H {0} U) (hs : S ⊆ U) (hv : V ⊆ U) :
    weighted m (enlarged m U p)
      (mass (C.move ht D hj (p:=p) hp)) ≤ C.coverCharge U S.card (mass D) := by
  have he₀ : Join.held (single e) j V = V ∪ S := by rw [Join.held,sites_single]
  have hx := C.weighed_mass (p:=p) ht D hj hp hb he hl hk hf₀ (single_height e)
    hU (he₀.symm ▸ union_subset hv hs) (i:=26) (d:=0) (Or.inl le_rfl) (Or.inl rfl)
  rw [pow_zero,one_mul,he₀,union_sdiff_left] at hx
  refine hx.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_max_left 1 C.slotPrice) (card_le_card sdiff_subset)) ?_)
  exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (mass_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
