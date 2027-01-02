module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch

/-! On the empty choice the output row is the actual conditional law, including every retained letter and its former joint state. -/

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
variable (s : Scope m U A B Z M)
    (hp : Draw.empty.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M Draw.empty)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) Draw.empty))

local notation "M₀" => target m M Draw.empty
local notation "R₀" => retained J Z Draw.empty v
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
    (f : Words C Z → Words C A → ℝ)
    {Q : Space F (r*(1/2+δ)) r U →L[ℝ] ℝ}
    {Q' : Space F (r*(1/2+δ)) r A →L[ℝ] ℝ}

local notation "J₀" => zone m t
local notation "L₀" => (fun _ : Site => K)
local notation "X₀" => retained (zone m t) Z Draw.empty v

set_option maxHeartbeats 1800000
variable (w : Finset Site → ℝ) (α : ℝ)
open Translation.Packet (empty_packet)
variable (η : Wide)
    (Q₀ : Space F (r*(1/2+δ)) r (target m M Draw.empty) →L[ℝ] ℝ)
local notation "V₀" => (state s hp v g l old d W η J)
local notation "W₀" => (resize s hp v g l old d W pad P K η J)
local notation "A₀" => Roster.lawsAt (A := target m M Draw.empty) pad P

theorem resize_law (x : Words C R₀) (a : Words C M₀) :
    W₀ x w a = (Law.array (A₀ x)).mass a • V₀ x := by
  rw [resize_empty,Roster.array_mass]
  exact congrArg (· • V₀ x) (prod_congr (target_empty m M).symm (fun _ _ => rfl))

theorem expected (x : Words C R₀) (z : Words C M₀ → ℝ) :
    (∑ a, Q₀ (W₀ x w a) * z a) =
      Q₀ (V₀ x) * (Law.array (A₀ x)).mean z := by
  simp only [resize_law,map_smul,smul_eq_mul,Law.mean,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem refund (x : Words C R₀) :
    ∑ a, W₀ x w a = V₀ x := by
  simp only [resize_law,← sum_smul,Law.total,one_smul]

theorem level (z : Words C Z → Words C M₀ → ℝ) :
    (∑ x : Words C R₀, ∑ a, Q₀ (W₀ x w a) * z (Roster.pull subset_union_left x) a) =
    ∑ x : Words C R₀, Q₀ (V₀ x) *
      (Law.array (A₀ x)).mean (z (Roster.pull subset_union_left x)) :=
  sum_congr rfl fun _ _ => expected s hp v g l old d W pad P K w η Q₀ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
