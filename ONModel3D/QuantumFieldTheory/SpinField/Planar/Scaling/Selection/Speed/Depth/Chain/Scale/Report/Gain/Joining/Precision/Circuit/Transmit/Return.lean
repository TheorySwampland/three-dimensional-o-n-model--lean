module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Expected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Empty

/-! The former stopped graph is read in place once the unused parent outputs and ordinary child letters are summed. -/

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
variable {Q₁ : Space F (r*(1/2+δ)) r Z →L[ℝ] ℝ}
    (h₁ : Reading η o Placement.empty Q₁) (h₀ : Reading η o Placement.empty Q₀)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hw : ∑ a, W a = Report.vacuum F u η)

theorem same_part (z : Words C Z → ℝ)
    {S : Finset (Finset Site)} (hs : S ∈ packets H (available H Z B)) (he : S = ∅) :
    Board.part g l η s.old old d W Q₁ z hs =
      Board.part g l η s.old old d W Q₁ z (empty_packet H _) := by
  subst S
  rfl

include h₁ h₀ hi hw pad in
theorem recovered (z : Words C Z → ℝ) :
    (∑ x : Words C R₀, Q₀ (V₀ x) * z (Roster.pull subset_union_left x)) =
      Board.part g l η s.old old d W Q₁ z (empty_packet H _) := by
  have hd : v.val ∈ packets H (available H Z B) := by
    rw [only]
    exact empty_packet H _
  have ht := restrict s.old (subset_union_left : Z ⊆ R₀) hd
    (Scope.old_packet hp v J) g l old d W pad h₁ h₀ hi
    (fits s hp v g J) z hw
  exact ht.trans (same_part (Q₁ := Q₁) s g l old d W η z hd (only v))

include h₁ h₀ hi hw in
theorem uncharged (z : Words C Z → ℝ) :
    (∑ x : Words C R₀, ∑ a, Q₀ (W₀ x w a) * z (Roster.pull subset_union_left x)) =
      Board.part g l η s.old old d W Q₁ z (empty_packet H _) := by
  refine Eq.trans ?_ (recovered (J := J) s hp v g l old d W pad η Q₀ h₁ h₀ hi hw z)
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul,← map_sum,refund]

include h₁ h₀ hi hw in
theorem past (z : Words C B → ℝ)
    (R : Space F (v₀) r B →L[ℝ] ℝ) (hR : Reading η o Placement.empty R) :
    (∑ x : Words C R₀, ∑ a, Q₀ (W₀ x w a) * z (Roster.pull (s.already J Draw.empty v) x)) =
      ∑ b, R (old b) * z b :=
  (uncharged s hp v g l old d W pad P K w η Q₀ h₁ h₀ hi hw
    (fun x => z (Roster.pull s.old x))).trans
    (Board.empty_part g l η s.old old d W Q₁ _ R z h₁ hR hw (fun _ => rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transmit
end
