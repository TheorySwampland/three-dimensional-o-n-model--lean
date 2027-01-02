module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Price

/-! The terminal estimate charges all letters of each real activity together and retains the old common test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal

open Finset Network Network.Flow Acceleration Calibration
open Letter.Period.Magnetic
open Slot (Mass)
open Support (Space Fiber)
open Roster (Words)
open Raise (Touched)
open Board (available)
open Parent (Length Entries)
open Cluster (site)
open Translation.Packet (packets mem_packets empty_packet)
open Exterior (Reading)
open scoped Classical

variable {κ C : Type} {F : Frame κ} {u r H δ : ℝ} {m n : ℕ} {B X : Finset Site}
    {E : Finset (Finset Site)} (g : Cluster.Scheme F u r H δ m n)
    (l : Length F u r δ) (η : Wide) (hB : B ⊆ X)
    (hd : E ∈ packets H (available H X B))
    (d : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (Q : Space F (r*(1/2+δ)) r X →L[ℝ] ℝ)

local notation "v₀" => r*(1/2+δ)
local notation "E₀" => And.right (mem_packets.mp hd)
local notation "V₀" => Board.vacant X B E
local notation "T₀" => Board.RoomFor.restrictLeft (Board.ready g l hB hd) η Q
set_option maxHeartbeats 1250000
open Circuit.Action (Uses)
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    {D : ι → Route} {G : Finset ι}
    {a : Input F u (r*(1/2+δ)) r D → Space F (r*(1/2+δ)) r B}
    {ξ : Ω → Input F u (r*(1/2+δ)) r D} {k : Ω → ℝ}
    {c : ℝ}
local notation "D₀" => rows D E₀ ∅
local notation "G₀" => Finset.image (Sum.inl : ι → Slots ι E ∅) G
variable {o : F.Tables} {O : Family} (hQ : Reading η o O Q)
    (y : Input F u (r*(1/2+δ)) r D)
    (hy : ∀ i ∉ G, ∀ j, ξ j i = y i)
local notation "b₀" => (fun j => load E₀ (ξ j) 0)
local notation "a₀" => added g η hd a
variable [Fintype C] (t : Words C B → ℝ)
    (pad : C) (hw : ∑ i, W i = Report.vacuum F u η)

local notation "P₀" => (fun j z => t z • a (ξ j))
local notation "M₀" => (∑ z, |t z|)
local notation "N₀" => (∏ i ∈ Gᶜ, ‖y i‖)

include hQ hy hw pad in
theorem entry (ha : Realized g η D a) (hc : 0 ≤ c)
    (hm : Majorant η D₀ G₀ b₀ k T₀ a₀ c) :
    |∑ j, Board.part g l η hB (P₀ j) d W Q (fun _ => k j) hd| ≤
      c * M₀ * N₀ * ∏ Y ∈ E, Activity.size (d Y) := by
  simp only [collapse g l η hB hd d W Q pad hw]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [sum_comm]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun w _ =>
    sum_charge g l η hB hd d Q hQ y hy t ha hc hm z w).trans_eq ?_)
  rw [← mul_sum,Arrival.amount_sum]

variable {R : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ} (hR : Reading η o O R)

include hQ hR hy hw in
theorem principal (ha : Realized g η D a) (hc : 0 ≤ c) (hm : Majorant η D G ξ k R a c) :
    |∑ j, Board.part g l η hB (P₀ j) d W Q (fun _ => k j) (empty_packet H _)| ≤
      c * M₀ * N₀ := by
  have he (j : Ω) :
      Board.part g l η hB (P₀ j) d W Q (fun _ => k j) (empty_packet H _) =
        ∑ z, t z * (k j * R (a (ξ j))) := by
    rw [Board.empty_part g l η hB _ _ _ Q _ R (fun _ => k j) hQ hR hw (fun _ => rfl)]
    exact sum_congr rfl fun z _ => by rw [map_smul,smul_eq_mul,mul_assoc,mul_comm _ (k j)]
  simp only [he,← sum_mul,← mul_sum]
  rw [abs_mul]
  exact (mul_le_mul (abs_sum_le_sum_abs ..) (hm.bound ha hR.tested hc y hy)
    (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
