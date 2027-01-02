module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Arrival.Divide

/-! Resolve each retained assignment into its old word, the activity coordinates and the genuinely required ordinary sites. -/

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

def fill (J : Finset (Grid m)) (z : Words C B)
    (a : Fin (Board.vacant (place J Z I p v) B v.val).card → C)
    (y : Touched C D₁) : Words C (place J Z I p v) :=
  (Arrival.divide (old s v J I) (packet hp v J I Z) pad).symm (z,y,a)

omit [Fintype C] in
theorem fill_data (z : Words C B) (a : Fin (U₀).card → C) (y : Touched C D₁) :
    let x := fill s hp v pad J z a y
    Roster.pull (old s v J I) x = z ∧ touches (packet hp v J I Z) x = y ∧ rests B v.val x = a :=
  Arrival.divide_symm (old s v J I) (packet hp v J I Z) pad z y a

theorem fill_scalar (z : Words C B) (a : Fin (U₀).card → C)
    (y : Touched C D₁) (b : Words C M₀) :
    let x := fill s hp v pad J z a y
    let hv := packet hp v J I Z
    resize s hp v hI g l prior d W pad P K η J x w b =
      scalar v pad P K w J x b •
        Rebase.rise g η (fits s hp v hI g J)
          ((Board.ready g l (old s v J I) hv).glue η
            ((Board.active_room g (Board.active_away hv)).glue η
              (prior z) (Raise.active g η D₁ d y))
            (Raise.idle g η l.small l.lattice W U₀ a)) := by
  obtain ⟨h₁,h₂,h₃⟩ := fill_data s hp v pad z a y
  dsimp only
  rw [resize,state,Board.board,h₁,h₂,h₃]

theorem ordinary_sites :
    U₀ ⊆ (Z \ B) ∪ (coreSites J I \ B) := by
  intro x hx
  obtain ⟨h,h₁⟩ := mem_sdiff.mp hx
  have hn : x ∉ B := fun h => h₁ (mem_union_left _ h)
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hn⟩)
  rcases mem_union.mp h with h|h
  · exact (h₁ (mem_union_right _ h)).elim
  exact mem_union_right _ (mem_sdiff.mpr ⟨h,hn⟩)

theorem requested (hZ : Z ⊆ B ∪ X) (hV : I ⊆ V) :
    U₀ ⊆ X ∪ coreSites J V := by
  refine (ordinary_sites v).trans (union_subset_union ?_
    (sdiff_subset.trans (biUnion_subset_biUnion_of_subset_left _ hV)))
  intro x hx
  exact (mem_union.mp (hZ (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
