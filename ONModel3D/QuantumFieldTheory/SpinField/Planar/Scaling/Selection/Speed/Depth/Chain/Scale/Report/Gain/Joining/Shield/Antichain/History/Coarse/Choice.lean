module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Cell

/-! Combine the ordinary input norms against the original joint estimate for each selected packet. The selection may depend on the whole old word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Acceleration Calibration Turn
open Register (Packet)
open Cluster (site)
open Translation.Packet (packets mem_packets)
open Board (available vacant touches rests)
open Roster (Words retained coreSites)
open Raise (Touched Record)
open Letter.Period.Magnetic.Packing (Grid)
open Regroup (options mem_options discarded)
open Draw (Marked)
open Transmit (target Scope)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {C : Type} {H : ℝ} {m : ℕ} {J : Finset (Grid m)}
    {U B A Z M X Y I V : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (s : Scope m U A B Z M) (hp : p.1 ∈ packets H (available H U B))
    (v : ↥(options m (A \ M) p)) (hI : I ⊆ target m M p)

local notation "R₀" => retained J Z p v
local notation "M₀" => target m M p
local notation "D₀" => discarded m p v.val
set_option maxHeartbeats 1100000
local notation "X₀" => place J Z I p v
open Network Network.Flow
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Exterior (Reading Separation)
variable {κ : Type} {F : Frame κ} {n : ℕ} {u r δ : ℝ} {o : F.Tables}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (prior : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    [Fintype C] (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
local notation "v₀" => r*(1/2+δ)
variable (η : Wide) (w : Finset Site → ℝ)
local notation "D₁" => Arrival.active (And.right (mem_packets.mp hp)) v
local notation "U₀" => Board.vacant (place J Z I p v) B (Subtype.val v)

open Real (exp)
open Raise (shrinkCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Shield.Terminal
local notation "m₁" => shrinkCost F η (width m:ℝ)⁻¹
local notation "r₁" => shrinkCost F η r * Activity.size W
local notation "V₀" => options m (A \ M) p
local notation "s₀" => Register.size (Sigma.fst p)
variable {k : ℝ}

def input_norm (J : Finset (Grid m)) (Z I B : Finset Site)
    (a : Fin (Board.vacant (place J Z I p v) B v.val).card → C) :=
  ‖Raise.idle g η l.small l.lattice W (Board.vacant (place J Z I p v) B v.val) a‖

def selected_price (J : Finset (Grid m)) (I : Finset Site) (z : Words C B)
    (a : Fin (Board.vacant (place J Z I p v) B v.val).card → C) :=
  ∑ y : Touched C D₁, ∑ b : Words C M₀,
    |scalar v pad P K w J (fill s hp v pad J z a y) b| * Arrival.amount d D₁ y

theorem input_bound (h₀ : I = ∅) :
    ∑ a, input_norm v g l W η J Z I B a ≤
      exp η.val * (max 1 r₁) ^ (Z \ B).card := by
  have hs : U₀ ⊆ Z \ B := by
    refine (ordinary_sites v).trans ?_
    simp [h₀,coreSites]
  have hr : 0 ≤ r₁ := mul_nonneg (Real.rpow_nonneg g.geometry.step.le _)
    (sum_nonneg fun _ _ => norm_nonneg _)
  exact (Raise.idle_cost g η l.small l.lattice W (B := U₀)).trans
    (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hr (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) (card_le_card hs))) (Real.exp_pos _).le)

theorem selected_bound (h₀ : I = ∅)
    (hc : Covered (A := A) (M := M) hp d pad P K w k J Z I) (z : Words C B) :
    (∑ v : ↥(V₀), ∑ a, input_norm v g l W η J Z I B a *
      selected_price s hp v d pad P K w J I z a) ≤
        (exp η.val * (max 1 r₁) ^ (Z \ B).card) * exp (-k * (s₀:ℝ)) := by
  let _ : Nonempty C := ⟨pad⟩
  refine combine_prices (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _))
    (fun v => input_norm v g l W η J Z I B)
    (fun v => selected_price s hp v d pad P K w J I z)
    (fun _ _ => norm_nonneg _) ?_ (fun v => input_bound v g l W η h₀) ?_
  · exact fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (abs_nonneg _) (Arrival.amount_nonneg ..)
  exact fun c => hc (fun v y => fill s hp v pad J z (c v) y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
