module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Fresh

/-! The initially empty state starts the next pruned board at the same point vacuum, with no correction to the pressure. -/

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
    {U B A Z M X Y I : Finset Site} {p : Marked} {D : Finset (Finset Site)}
    (V : Finset Site) (s : Scope m U A ∅ ∅ ∅)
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


variable (hP : ∀ y ∈ A, Parent.Central J (P y)) (hK : Parent.Central J K)

variable (f : Words C ∅ → Words C A → ℝ) (hf : ∀ z, Reads V (f z))
    {Q : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}
    (hQ : Reading η o Placement.empty Q)

open Translation.Packet (empty_packet)
local notation "B₀" => Board.start C F (v₀) r η

include hi hw hP hK hf hQ in
theorem first (α : ℝ) :
    branch V s g l B₀ d d' W pad P K f η J Q w α Draw.empty =
      Board.read g l η (empty_subset A) B₀ d' W Q (f (Transmit.emptyWord C)) / α := by
  rw [← branch_eq V s g l B₀ d d' W pad P K η w hi hw hP hK f hf hQ]
  exact Transmit.first s (empty_packet H _) g l d d' W pad P K f w α η J Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
