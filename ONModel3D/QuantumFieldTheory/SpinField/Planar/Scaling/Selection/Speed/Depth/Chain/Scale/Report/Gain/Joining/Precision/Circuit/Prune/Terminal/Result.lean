module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal.Tail

/-! Bound the complete terminal expectation. Only the nonempty packets pay the price of the top box. -/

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
variable {q t₀ c₁ : ℝ}
    {R : Space F (r*(1/2+δ)) r B →L[ℝ] ℝ} (hR : Reading η o O R)
    (ha : Realized g η D a) (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁)
    (hm : Majorant η D G ξ k R a c)
    (hn : ∀ E : Finset (Finset Site), ∀ hd : E ∈ packets H (available H X B),
      E.Nonempty →
      Majorant η (rows D (mem_packets.mp hd).2 ∅)
        (G.image (Sum.inl : ι → Slots ι E ∅))
        (fun j => load (mem_packets.mp hd).2 (ξ j) 0) k
        ((Board.ready g l hB hd).restrictLeft η Q) (added g η hd a) c₁)
    (hq : 1 ≤ q) (hd₀ : Fast.On q (labels H X) d t₀) (ht : 0 ≤ t₀) (hs : t₀ ≤ 1)

include hQ hy hw pad hR ha hc hc₁ hm hn hq hd₀ ht hs

theorem read :
    |∑ j, Board.read g l η hB (P₀ j) d W Q (fun _ => k j)| ≤
      (c + (2:ℝ)^(labels H X).card * c₁ * t₀) * M₀ * N₀ := by
  have hM : 0 ≤ M₀ := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 ≤ N₀ := prod_nonneg fun _ _ => norm_nonneg _
  have hp' := mul_nonneg (mul_nonneg hc₁ hM) hp
  simp only [Board.read]
  rw [sum_comm]
  refine le_trans (charge_packets _ (mul_nonneg hp' ht)
    (principal g l η hB d W Q hQ y hy t hw hR ha hc hm) ?_) (le_of_eq (by ring))
  intro p hE
  exact (entry g l η hB p.property d W Q hQ y hy t pad hw ha hc₁
    (hn p.val p.property hE)).trans
      (mul_le_mul_of_nonneg_left (last_cost p.property d hq hd₀ ht hs hE) hp')

theorem divided (pressure : ℝ) :
    |∑ j, Board.read g l η hB (P₀ j) d W Q (fun _ => k j) / pressure| ≤
      (c + (2:ℝ)^(labels H X).card * c₁ * t₀) * M₀ * N₀ / |pressure| := by
  rw [← sum_div,abs_div]
  exact div_le_div_of_nonneg_right (read g l η hB d W Q hQ y hy t pad hw hR
    ha hc hc₁ hm hn hq hd₀ ht hs) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Terminal
end
