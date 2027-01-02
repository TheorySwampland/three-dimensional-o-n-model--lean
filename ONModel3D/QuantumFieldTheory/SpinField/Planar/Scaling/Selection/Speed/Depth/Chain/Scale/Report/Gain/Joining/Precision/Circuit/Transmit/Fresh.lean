module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Unit

/-! When no letter has stopped yet, the empty choice leaves precisely the original point vacuum on the next board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit

open Finset Acceleration Turn
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry Packet)
open Translation.Packet (packets mem_packets)
open Board (available vacant)
open Roster (Words Ledger pull retained far)
open Regroup (options mem_options Far together)
open Draw (Marked Choice output)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X Y : Finset Site}
    {T D : Finset (Finset Site)} {p : Marked} {J : Finset (Grid m)}

set_option maxHeartbeats 900000
variable (s : Scope m U A ∅ ∅ ∅)
    (hp : Draw.empty.1 ∈ packets H (available H U ∅))
    (ht : T ∈ packets H (available H A (target m ∅ Draw.empty)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ ∅) Draw.empty))

local notation "M₀" => target m ∅ Draw.empty
local notation "R₀" => retained J ∅ Draw.empty v
local notation "C₀" => vacant A (target m M Draw.empty) T
local notation "E₀" => labels H U
open Network Network.Flow Calibration
open Letter.Period.Magnetic
open Slot (Mass Room)
open Support (Space)
open Parent (Length Entries)
open Initial.Place (Invariant)
open Report (zone)
open Exterior (Reading Separation)
open Regroup (discarded)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

variable {κ F₀ : Type} {F : Frame κ} {n : ℕ} {γ t : ℝ} {η : Wide}
    (g : Cluster.Scheme F u r H δ m n) (l : Length F u r δ)
    (h : Room F u η γ) {o : F.Tables}
    (b : Gap.Physical.Block F m u t)

local notation "v₀" => r*(1/2+δ)
variable {C : Type} [Fintype C]
    (old : Words C B → Space F (r*(1/2+δ)) r B)
    (d d' : Entries C F (r*(1/2+δ)) r) (W : C → Mass F u)
    (pad : C) (P : Site → Word C m → Law C) (K : Word C m → Law C)
    (f : Words C ∅ → Words C A → ℝ)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}

local notation "J₀" => zone m t
local notation "L₀" => (fun _ : Site => K)
local notation "X₀" => retained (zone m t) ∅ Draw.empty v

set_option maxHeartbeats 1800000
variable (w : Finset Site → ℝ) (α : ℝ)
open Translation.Packet (empty_packet)
open Board (start)
open Support (unit point)
variable (η : Wide)
local notation "b₀" => Board.start C F (v₀) r η

theorem no_word (J : Finset (Grid m)) : retained J ∅ Draw.empty v = ∅ := by
  rw [retained_empty]
  simp [Roster.coreSites]

theorem fresh (J : Finset (Grid m)) (x : Words C (retained J ∅ Draw.empty v)) (a : Words C M₀) :
    resize s hp v g l b₀ d W pad P K η J x w a =
      point η (unit F (v₀) r M₀) := by
  rw [resize_empty,prod_empty,one_smul,state]
  rw [board_blank g l d W η (no_word v J) (only v),Rebase.rises]
  exact congrArg (point η) (Seed.assemble_unit _)

def emptyWord (C : Type) : Words C ∅ := fun i => (notMem_empty _ i.property).elim

include hp in
theorem first (J : Finset (Grid m)) (Q' : Space F (v₀) r A →L[ℝ] ℝ) :
    branch s g l b₀ d d' W pad P K f η J Q' w α Draw.empty =
      Board.read g l η (empty_subset A) b₀ d' W Q' (f (emptyWord C)) / α := by
  let _ : Unique ↥(options m (A \ ∅) Draw.empty) := unique _ _
  rw [branch,dite_eq_left hp,Fintype.sum_unique]
  let y : ↥(options m (A \ ∅) Draw.empty) := default
  let _ : Unique (Words C (retained J ∅ Draw.empty y)) := by
    rw [no_word]
    exact ⟨⟨emptyWord C⟩,fun x => funext fun i => (notMem_empty _ i.property).elim⟩
  rw [Fintype.sum_unique]
  have h₀ (z : Words C ∅) : z = emptyWord C :=
    funext fun i => (notMem_empty _ i.property).elim
  let x : Words C (retained J ∅ Draw.empty y) := default
  refine Eq.trans ?_ (congrArg (fun z => Board.read g l η (empty_subset A)
    b₀ d' W Q' (f z) / α) (h₀ (Roster.pull (empty_subset _) x)))
  exact congrArg (· / α) (read_blank g l d' W η (target_empty m ∅) _ _
    (fresh s hp y g l d W pad P K w η J x) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
