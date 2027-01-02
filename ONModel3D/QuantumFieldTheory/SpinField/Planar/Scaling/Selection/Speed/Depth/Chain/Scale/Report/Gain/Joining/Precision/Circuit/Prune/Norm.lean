module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Rests

/-! Estimate a rescaled vacant board by summing the old letters and only those ordinary letters actually present. -/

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
open Real (exp)
open Raise (shrinkCost)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable (η : Wide) (hB : B ⊆ X) (hd : D ∈ packets H (available H X B))

local notation "m₁" => shrinkCost F η (width m:ℝ)⁻¹
local notation "r₁" => shrinkCost F η r * Activity.size W

theorem rise_rate (hx : Rebase.Inside m r δ X Y) :
    (Rebase.layout g hx).cost η.val = exp η.val * m₁ ^ X.card := by
  rw [Support.Layout.cost,Fin.prod_univ_one]
  rfl

theorem rise_norm (hx : Rebase.Inside m r δ X Y) (x : Space F (v₀) r X) :
    ‖Rebase.rise g η hx x‖ ≤ (Rebase.layout g hx).cost η.val * ‖x‖ := by
  rw [Rebase.realign]
  simpa only [Fin.prod_univ_one] using (Rebase.layout g hx).product_bound η g.protect
    (g.room.trans_lt g.small) (fun _ => x)

omit [Fintype C] in
theorem no_active (h : Packet H ∅) (x : Touched C h) :
    ‖Raise.active g η h d x‖ ≤ exp η.val := by
  refine ((Raise.occupied g h).product_bound η g.protect (g.room.trans_lt g.small)
    (fun i => d (site h i) (x i))).trans ?_
  rw [Raise.occupied_cost]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (le_of_eq (prod_eq_one fun i _ => Fin.elim0 i))

theorem base_norm (h : ∅ ∈ packets H (available H X B)) :
    (∑ x : Words C X, ‖Board.board g l η hB h prior d W x‖) ≤
      (Activity.size prior * exp η.val) *
        (exp η.val * r₁ ^ (X \ B).card) := by
  let Z := Board.vacant X B ∅
  let V := Raise.idle g η l.small l.lattice W Z
  have he : Z = X \ B := by simp [Z,Board.vacant,Register.support]
  let f (y : Words C B) (a : Fin Z.card → C) := (‖prior y‖ * exp η.val) * ‖V a‖
  have h₁ (x : Words C X) : ‖Board.board g l η hB h prior d W x‖ ≤
      f (Roster.pull hB x) (rests B ∅ x) :=
    (Board.board_bound g l η hB h prior d W x).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (no_active g d η _ _) (norm_nonneg _))
        (norm_nonneg _))
  refine (sum_le_sum (fun x _ => h₁ x)).trans ?_
  rw [Board.cut_sum hB f]
  have h₂ : Activity.size V ≤ exp η.val * r₁ ^ (X \ B).card :=
    (Raise.idle_cost g η l.small l.lattice W (B := Z)).trans_eq (by rw [he])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (Real.exp_pos _).le))
  unfold f Activity.size
  simp only [← mul_sum,← sum_mul]
  exact le_rfl

theorem vacant_norm (hD : D = ∅) (hx : Rebase.Inside m r δ X Y) :
    (∑ x : Words C X, ‖Rebase.rise g η hx (Board.board g l η hB hd prior d W x)‖) ≤
      exp (3 * η.val) * m₁ ^ X.card * Activity.size prior * r₁ ^ (X \ B).card := by
  subst D
  refine (sum_le_sum (fun x _ => rise_norm g η hx (Board.board g l η hB hd prior d W x))).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (base_norm g l prior d W η hB hd)
    ((Rebase.layout g hx).cost_pos _).le).trans_eq ?_
  rw [rise_rate,show 3*η.val = η.val + η.val + η.val by ring,Real.exp_add,Real.exp_add]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
