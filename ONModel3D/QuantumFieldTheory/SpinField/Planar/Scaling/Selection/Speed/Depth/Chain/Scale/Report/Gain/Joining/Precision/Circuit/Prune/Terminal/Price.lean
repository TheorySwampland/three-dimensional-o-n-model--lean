module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Mask

/-! Integrate the final activities and all previously paid variables against their actual signed measures. -/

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

include hQ hy in
theorem price (ha : Realized g η D a) (hc : 0 ≤ c)
    (hm : Majorant η D₀ G₀ b₀ k T₀ a₀ c)
    (τ : ∀ i, Space F (v₀) r (site E₀ i)) :
    |∑ j, k j * T₀ (a₀ (load E₀ (ξ j) τ))| ≤
      c * ((∏ i ∈ Gᶜ, ‖y i‖) * ∏ i, ‖τ i‖) := by
  have ht := (Board.ready g l hB hd).restrict_left η Q hQ
  have he := (last_graph g l η hd ha).assess (G₀)ᶜ k b₀ ht.tested hc hm (load E₀ y τ)
  simpa only [supply E₀ y hy τ,load_price] using he

variable [Fintype C] (t : Words C B → ℝ)
local notation "P₀" => (fun j z => t z • a (ξ j))
local notation "d₀" => (fun w : Touched C E₀ => fun i => d (site E₀ i) (w i))

omit [Fintype C] [Fintype ι] [DecidableEq ι] [Fintype Ω] in
theorem charge_at (z : Words C B) (w : Touched C E₀) (j : Ω) :
    T₀ ((Board.active_room g (Board.active_away hd)).glue η
        (t z • a (ξ j)) (Raise.active g η E₀ d w)) * k j =
      t z * (k j * T₀ (a₀ (load E₀ (ξ j) (d₀ w)))) := by
  rw [Board.RoomFor.glue,map_smul,_root_.smul_apply,map_smul,map_smul,smul_eq_mul]
  rw [mul_assoc,mul_comm _ (k j)]
  rfl

omit [Fintype C] in
include hQ hy in
theorem sum_charge (ha : Realized g η D a) (hc : 0 ≤ c)
    (hm : Majorant η D₀ G₀ b₀ k T₀ a₀ c)
    (z : Words C B) (w : Touched C E₀) :
    |∑ j, T₀ ((Board.active_room g (Board.active_away hd)).glue η
        (t z • a (ξ j)) (Raise.active g η E₀ d w)) * k j| ≤
      (c * |t z| * ∏ i ∈ Gᶜ, ‖y i‖) * Arrival.amount d E₀ w := by
  rw [sum_congr rfl (fun j _ => charge_at (a := a) (ξ := ξ) (k := k)
    g l η hB hd d Q t z w j),← mul_sum,abs_mul]
  refine (mul_le_mul_of_nonneg_left (price g l η hB hd Q hQ y hy ha hc hm (d₀ w))
    (abs_nonneg _)).trans_eq ?_
  unfold Arrival.amount
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
