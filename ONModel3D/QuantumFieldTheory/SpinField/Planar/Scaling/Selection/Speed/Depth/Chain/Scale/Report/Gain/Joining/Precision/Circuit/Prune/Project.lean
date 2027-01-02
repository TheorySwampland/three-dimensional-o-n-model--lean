module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Hidden
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Attach

/-! Eliminate unread parent outcomes and their unused child inputs before the common exterior measurement. -/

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
variable (η : Wide)
    (w : Finset Site → ℝ)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : ∑ a, W a = Report.vacuum F u η)

local notation "E₀" => Transmit.state s hp v g l prior d W η J
local notation "F₀" => state s hp v hI g l prior d W η J
local notation "Y₁" => Roster.rest (retained J Z p v) (fun _ : Unit => place J Z I p v)
local notation "Z₁" => Finset.image Action.Port.letter Y₁
variable (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)
local notation "R₁" => Transmit.resize s hp v g l prior d W pad P K η J
local notation "S₁" => resize s hp v hI g l prior d W pad P K η J

include hi hw hP hK in
theorem project (f : Words C Z → Words C M₀ → ℝ) (hf : ∀ z, Reads I (f z)) :
    Board.EqualAt η o
      (∑ x : Words C R₀, ∑ a, f (Roster.pull subset_union_left x) a • R₁ x w a)
      (∑ y : Words C X₀, ∑ a, f (Roster.pull subset_union_left y) a • S₁ y w a) := by
  let z (y : Words C X₀) := ∑ a, scalar v pad P K w J y a * f (Roster.pull subset_union_left y) a
  refine Eq.mp ?_ (hidden s hp v hI g l prior d W pad η hi hw z)
  refine congrArg₂ (Board.EqualAt η o) ?_ ?_
  · refine sum_congr rfl fun x _ => ?_
    have he := projected s hp v hI pad P K w hP hK x _ (hf (Roster.pull subset_union_left x))
    change (∑ a, scalar v pad P K w J (Roster.pull (sub v hI J Z) x) a *
      f (Roster.pull subset_union_left x) a) • E₀ x = _
    rw [← he,sum_smul]
    refine sum_congr rfl fun a _ => ?_
    rw [Arrival.resize,mul_smul]
    exact smul_comm ..
  refine sum_congr rfl fun y _ => ?_
  unfold z
  rw [sum_smul]
  refine sum_congr rfl fun a _ => ?_
  rw [resize,mul_smul]
  exact smul_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
