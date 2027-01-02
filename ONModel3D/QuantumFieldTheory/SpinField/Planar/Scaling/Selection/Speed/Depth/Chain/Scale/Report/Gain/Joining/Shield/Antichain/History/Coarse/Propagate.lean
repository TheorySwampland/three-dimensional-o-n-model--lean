module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Leading

/-! Carry the uniform leading estimate across a genuine history. Each nonempty arrival uses its own depth reserve, while empty moves preserve the leading term exactly. -/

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

include hQ hv hu hb he hl hk hf hat in
theorem propagate (e : ∀ x ∈ live A, x.val.1 < j) (hj₀ : 0 < j)
    (hg : ∀ x, |g x| ≤ 1) (hz : 0 ≤ Z₀) (hs : C.StableBound ha g D k Z₀) :
    C.StableBound ha g D₁ k Z₀ := by
  obtain ⟨U,hv',hU,h₁,h₂⟩ := hs
  have hs₀ : X₀ ⊆ U := by rw [Join.held,no_sites e,union_empty]; exact hv'
  refine ⟨enlarged m U p,next_contained hs₀,
    Coarse.enlarge_linked C.scheme.geometry hU hs₀ hat (mem_packets.mp hp).2,?_⟩
  have hw : 1 ≤ W := one_le_two.trans hb
  have hb₀ : W^26 * weighted m U (mass D) ≤ W^(26*j) * Z₀ := by
    refine (mul_le_mul_of_nonneg_left h₁ (pow_nonneg (Nat.cast_nonneg _) _)).trans_eq ?_
    rw [← mul_assoc,← pow_add,show 26+26*(j-1) = 26*j by omega]
  have hx {i d : ℕ} := C.after_charge (p:=p) (i:=i) (d:=d) hc D hj hp hb he hl hk hf e hU hv'
  constructor
  · have ht := (hx (i:=26) (d:=0) (Or.inl le_rfl) (Or.inl rfl)).trans hb₀
    rwa [pow_zero,one_mul] at ht
  rcases Coarse.packet_or_empty p with hp'|rfl
  · left
    apply le_of_mul_le_mul_left _ (pow_pos (zero_lt_one.trans_le hw) (32*j))
    refine (hx (i:=26) (Or.inl le_rfl) (Or.inr ⟨rfl,hp'⟩)).trans (hb₀.trans ?_)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (by omega)) hz
  rcases h₂ with h₂|h₂
  · by_cases hu' : 52 ≤ U.card
    · left
      have ht := hx (i:=0) (d:=0) (Or.inr hu') (Or.inl rfl)
      rw [pow_zero,one_mul,one_mul] at ht
      exact ht.trans h₂
    right
    rw [C.stable ha g hc D hj h b hQ hu (no_sites e)]
    exact C.local_leading ha g D hQ hv hg
      (hv'.trans ((Coarse.small_window C.scheme.geometry.positive.le hU (by omega)).trans
        subset_union_right)) hw h₂
  right
  rw [C.stable ha g hc D hj h b hQ hu (no_sites e)]
  exact h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
