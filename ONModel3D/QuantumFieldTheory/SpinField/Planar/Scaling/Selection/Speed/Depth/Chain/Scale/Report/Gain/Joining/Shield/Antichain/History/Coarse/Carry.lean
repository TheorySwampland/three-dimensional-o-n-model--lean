module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Visited

/-! The initial step pays the newly read letters exactly once. Later steps only evolve the stored graph. -/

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

include hb he hl hk hf in
theorem after_charge (e : ∀ x ∈ live A, x.val.1 < j) (h : Linked H {0} U)
    (hv : V ⊆ U) {i d : ℕ} (hi : 26 ≤ i ∨ 52 ≤ U.card)
    (hd : d = 0 ∨ d = 32*j ∧ p.1.Nonempty) :
    W^d * weighted m (enlarged m U p) (mass D₁) ≤ W^i * weighted m U (mass D) := by
  have h₀ : X₀ = V := by rw [Join.held,no_sites e,union_empty]
  have h₁ := C.weighed_mass (p:=p) hc D hj hp hb he hl hk hf
    (fun x hx => (e x hx).le) h (h₀.symm ▸ hv) hi hd
  have h₂ : X₀ \ V = ∅ := by rw [h₀]; exact sdiff_self
  rwa [h₂,card_empty,pow_zero,mul_one] at h₁

omit [Fintype B] in
theorem next_contained (hv : X₀ ⊆ U) :
    Y₀ ⊆ enlarged m U p :=
  union_subset_union (image_subset_image hv) Subset.rfl

def starting (R n : ℕ) :=
  W^26 * weighted m (box R) (Board.startSize F B (w₀) r C.η) *
    (max 1 C.slotPrice)^n

theorem starting_nonneg (R n : ℕ) : 0 ≤ C.starting R n :=
  mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by
      rw [Board.startSize,Activity.size]
      exact sum_nonneg fun _ _ => norm_nonneg _)))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)

variable {S : Finset Site} {R : ℕ} (e : ∀ y ∈ S, (j,y) ∈ L.nodes)
    (ht : C.Covered (single e) N) (hf₀ : C.Funded (single e) N k₁)
    (hp₀ : p.1 ∈ packets H (Board.available H (C.area j) ∅))

include hb he hl hk hf₀ in
theorem first_charge (hs : S ⊆ box R) :
    weighted m (enlarged m (box R) p)
      (mass (C.move ht (Stock.origin (C.area j) F (w₀) r C.η z) hj (p:=p) hp₀)) ≤
        C.starting R S.card := by
  have he₀ : Join.held (single e) j ∅ = S := by rw [Join.held,sites_single,empty_union]
  have hx := C.weighed_mass (p:=p) ht (Stock.origin (C.area j) F (w₀) r C.η z) hj hp₀
    hb he hl hk hf₀ (single_height e) (Coarse.linked_box C.scheme.geometry.one R)
    (he₀.symm ▸ hs) (i:=26) (d:=0) (Or.inl le_rfl) (Or.inl rfl)
  rw [pow_zero,one_mul,he₀,sdiff_empty,origin_mass] at hx
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
