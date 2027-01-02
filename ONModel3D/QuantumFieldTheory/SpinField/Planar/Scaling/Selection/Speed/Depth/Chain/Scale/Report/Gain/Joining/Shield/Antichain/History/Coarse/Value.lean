module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Remainder

/-! Divide the genuine terminal reading by the common pressure. Only the final remainder uses the coarse mass estimate. -/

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

open Precision.Fast (On)
open Precision.Circuit.Board (terminalRate terminalRate_nonneg)
variable {K q t : ℝ}

def finalCharge (k : ℕ) (Z₀ : ℝ) := (1+C.windowNorm k*Z₀)/(1/2)

theorem finalCharge_nonneg (k : ℕ) (hz : 0 ≤ Z₀) : 0 ≤ C.finalCharge k Z₀ :=
  div_nonneg (add_nonneg zero_le_one (mul_nonneg (C.window_nonneg _) hz)) (by norm_num)

include hQ hv in
theorem stable_value (he : ∀ x ∈ live A, x.val.1 < j) (hg : ∀ x, |g x| ≤ 1)
    (hq : 1 ≤ q) (hd : On q (C.pieces j) (C.d j) t)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hK : Activity.size C.W ≤ K)
    (hw : 1 ≤ W) (hz : 0 ≤ Z₀) (hs : C.StableBound ha g D k Z₀)
    (hk : C.area j = box k) (hp : 1/2 ≤ C.pressure)
    (h₀ : ‖C.Q (box k)‖ * ((W^26)^j * Z₀) * (terminalRate F B C.η r K H (box k) * t) ≤ 1) :
    |C.value ha g j D| ≤ C.finalCharge k Z₀ := by
  obtain ⟨h₁,h₂⟩ := C.controlled_top ha g D hQ hv hg (D.inside.trans hk.subset) hw hz hs
  have h₃ := C.terminal_error ha g D he hg hq hd ht ht' hK
  have h₄ : ‖C.Q (C.area j)‖ * mass D *
      (terminalRate F B C.η r K H (C.area j) * t) ≤ 1 := by
    rw [← hk] at h₀
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
      (mul_nonneg (terminalRate_nonneg ..) ht)).trans h₀
  have ht₀ := abs_add_le (C.value ha g j D - C.leading ha g D / C.pressure)
    (C.leading ha g D / C.pressure)
  rw [sub_add_cancel] at ht₀
  refine ht₀.trans ?_
  rw [abs_div]
  refine (add_le_add (h₃.trans (div_le_div_of_nonneg_right h₄ (abs_nonneg _)))
    (div_le_div_of_nonneg_right h₂ (abs_nonneg _))).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_left
    (add_nonneg zero_le_one (mul_nonneg (C.window_nonneg _) hz))
    (by norm_num : (0:ℝ) < 1/2) (hp.trans (le_abs_self _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Course
end
