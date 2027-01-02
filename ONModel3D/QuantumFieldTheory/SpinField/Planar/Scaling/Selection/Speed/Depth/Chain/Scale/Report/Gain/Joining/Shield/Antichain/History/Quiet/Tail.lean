module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Quiet.Mass

/-! Follow the genuine empty history from a completed observation to the top. The leading reading is unchanged and all mass growth beyond a bounded prefix is at most cubic. -/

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

include hQ hu hm hb hη hl in
theorem quiet_tail (hi : j ≤ N) (e : ∀ x ∈ live A, x.val.1 < j)
    (hr : V ⊆ box R) (hk : V.card ≤ k) :
    ∃ Y, ∃ D' : Stock B F (w₀) r L (C.area N) Y,
      C.baseline ha g hc D = C.value ha g N D' ∧
      C.leading ha g D' = C.leading ha g D ∧
      mass D' ≤ growth m k R (N-j) * mass D := by
  induction hi using Nat.decreasingInduction generalizing V R with
  | self =>
    exact ⟨V,D,C.baseline_end ha g hc D,rfl,
      le_mul_of_one_le_left (mass_nonneg _) (growth_base hb ..)⟩
  | of_succ j hj ih =>
    let D₀ := C.move hc D hj (p := Draw.empty) (empty_packet ..)
    let V₀ := target m (parents A j V) Draw.empty
    have he : V₀ = V.image (index 0 m) := by
      rw [show V₀ = _ from Transmit.target_empty ..,parents,no_sites e,union_empty]
    have hr₀ : V₀ ⊆ box (R-1) := he.symm ▸ smaller hm hr
    have hk₀ : V₀.card ≤ k := by rw [he]; exact card_image_le.trans hk
    obtain ⟨Y,D',h₁,h₂,h₃⟩ := ih D₀ (fun x hx => Nat.lt_succ_of_lt (e x hx)) hr₀ hk₀
    refine ⟨Y,D',(C.baseline_step ha g hc D hj).trans h₁,
      h₂.trans (C.stable ha g hc D hj h b hQ hu (no_sites e)),h₃.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (C.quiet_after hc D hj e hb hη hl)
      (growth_nonneg ..)).trans ?_
    rw [← mul_assoc,show N-j = N-(j+1)+1 by omega]
    exact mul_le_mul_of_nonneg_right (growth_step hb hr hk _) (mass_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
