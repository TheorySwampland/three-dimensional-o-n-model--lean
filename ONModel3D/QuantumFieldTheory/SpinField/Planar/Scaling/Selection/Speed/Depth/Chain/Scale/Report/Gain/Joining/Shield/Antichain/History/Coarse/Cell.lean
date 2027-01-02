module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Idle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Decay.Rate
import Mathlib.Tactic.Ring

/-! Estimate each chosen row at a level with no further child requests. Only the old support and the active packet contribute to its change of scale. -/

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

include hp in
theorem bare_card (h₀ : I = ∅) : (X₀).card ≤ Z.card + s₀ := by
  simp [place,h₀,coreSites]
  refine (card_union_le ..).trans (Nat.add_le_add_left ?_ _)
  rw [(Arrival.active (mem_packets.mp hp).2 v).support_card]
  exact sum_le_sum_of_subset (mem_options.mp v.property).1

omit [Fintype C] in
theorem active_amount (h : Packet H D) (y : Touched C h) :
    ‖Raise.active g η h d y‖ ≤ exp η.val * Arrival.amount d h y := by
  refine ((Raise.occupied g h).product_bound η g.protect (g.room.trans_lt g.small)
    (fun i => d (site h i) (y i))).trans_eq ?_
  rw [Raise.occupied_cost]
  rfl

theorem bare_resize (hm : 1 ≤ m₁) (h₀ : I = ∅) (z : Words C B)
    (a : Fin (U₀).card → C) (y : Touched C D₁) (b : Words C M₀) :
    let x := fill s hp v pad J z a y
    ‖resize s hp v hI g l prior d W pad P K η J x w b‖ ≤
      exp (η.val+η.val) * m₁ ^ (Z.card+s₀) * ‖prior z‖ *
        (‖Raise.idle g η l.small l.lattice W U₀ a‖ *
          (|scalar v pad P K w J x b| * Arrival.amount d D₁ y)) := by
  let x := fill s hp v pad J z a y
  have h := Board.board_bound g l η (old s v J I) (packet hp v J I Z) prior d W x
  obtain ⟨h₁,h₂,h₃⟩ := fill_data s hp v pad z a y
  rw [h₁,h₂,h₃] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (active_amount g d η _ _) (norm_nonneg _)) (norm_nonneg _))
  let t := fits s hp v hI g J
  have ht : (Rebase.layout g t).cost η.val ≤ exp η.val * m₁ ^ (Z.card+s₀) := by
    rw [rise_rate]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (bare_card hp v h₀)) (Real.exp_pos _).le
  dsimp only
  rw [resize,state,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((rise_norm g η t _).trans
    (mul_le_mul ht h' (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le
      (pow_nonneg (zero_le_one.trans hm) _)))) (abs_nonneg _)).trans_eq ?_
  rw [Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
