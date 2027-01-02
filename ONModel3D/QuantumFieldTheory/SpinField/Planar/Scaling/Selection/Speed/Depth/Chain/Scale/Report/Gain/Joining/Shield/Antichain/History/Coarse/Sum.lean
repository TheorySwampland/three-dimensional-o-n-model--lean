module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.History.Coarse.Choice
import Mathlib.Tactic.Ring

/-! Sum a complete transition with no future child requests. Preserve the joint charge while summing the old and ordinary letters. -/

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

theorem bare_option (hm : 1 ≤ m₁) (h₀ : I = ∅) :
    (∑ x : Words C X₀, ∑ b, ‖resize s hp v hI g l prior d W pad P K η J x w b‖) ≤
      ∑ z : Words C B, exp (η.val+η.val) * m₁ ^ (Z.card+s₀) * ‖prior z‖ *
        (∑ a, input_norm v g l W η J Z I B a * selected_price s hp v d pad P K w J I z a) := by
  rw [Arrival.word_sum (old s v J I) (packet hp v J I Z) pad]
  refine sum_le_sum fun z _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [selected_price,mul_sum]
  exact sum_le_sum fun y _ => sum_le_sum fun b _ =>
    bare_resize s hp v hI g l prior d W pad P K η w hm h₀ z a y b

theorem bare_mass (hm : 1 ≤ m₁) (h₀ : I = ∅)
    (hc : Covered (A := A) (M := M) hp d pad P K w k J Z I) :
    (∑ v : ↥(V₀), ∑ x : Words C (place J Z I p v),
      ∑ b, ‖resize s hp v hI g l prior d W pad P K η J x w b‖) ≤
      Decay.factor F η m (Z.card+s₀) * Activity.size prior *
        (max 1 r₁) ^ (Z \ B).card * exp (-k * (s₀:ℝ)) := by
  refine (sum_le_sum (fun v _ =>
    bare_option s hp v hI g l prior d W pad P K η w hm h₀)).trans ?_
  rw [Activity.size,mul_sum,sum_mul,sum_mul]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (selected_bound s hp g l d W pad P K η w h₀ hc z)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hm) _))
      (norm_nonneg _))).trans_eq ?_
  rw [Decay.factor,show 3*η.val = η.val + η.val + η.val by ring,
    Real.exp_add (η.val+η.val) η.val]
  ring

theorem bare_bound (hb : 2 ≤ (width m:ℝ)) (he : η.val ≤ 1/10)
    (hl : Placement.loss F η.val ≤ 1) (h₀ : I = ∅)
    (hc : Covered (A := A) (M := M) hp d pad P K w k J Z I) :
    (∑ v : ↥(V₀), ∑ x : Words C (place J Z I p v),
      ∑ b, ‖resize s hp v hI g l prior d W pad P K η J x w b‖) ≤
      (width m:ℝ) ^ (2+(Z.card+s₀)) * Activity.size prior *
        (max 1 r₁) ^ (Z \ B).card * exp (-k * (s₀:ℝ)) := by
  refine (bare_mass s hp hI g l prior d W pad P K η w
    (Decay.shrink hb hl).1 h₀ hc).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Decay.factor_le hb he hl le_rfl)
      (sum_nonneg fun _ _ => norm_nonneg _))
    (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
