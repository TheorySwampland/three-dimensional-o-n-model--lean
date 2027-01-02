module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Physical

/-! An observed word has one sum over the initial packets, with each packet evaluated on the same chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin

open Finset Network Network.Flow Acceleration Calibration
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Support (Space Fiber)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed
open Direct.Stack (Same Symmetric)
open Mark.Tree (nodes nodes_join)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v w r : ℝ} {X Y Z : Finset Site} {η : Wide}

open Precision.Circuit
open Precision.Circuit.Action (Atom Port Uses Input Rendered Sample)
open Scaling.Selection.Letter.Period.Magnetic
open Initial.Place (act)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Acceleration.Support (Layout)
open Slot (scale)
open Precision.Circuit.Exterior (act_one)

variable {H δ : ℝ} {m n ℓ : ℕ} {B : Finset Site}
    (g : Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Parent.Length F u (scale F ℓ).val δ)
    (hs : (scale F ℓ).val/2 < 1/2)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "v₀" => Subtype.val (scale F ℓ) * (1/2+δ)
set_option maxHeartbeats 1100000

variable {θ : Wide} {K : ℝ} {T : Finset Site} {A E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : ∀ X, Bare F v (scale F ℓ).val X η θ K)
    (S : Start.Source F v (scale F ℓ).val θ E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u) (x : ↥T → A)

open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic.Recovery (reprice)
open Passive (Compatible)

variable (W : Site → A → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (t : ℝ) (e : E)

open Register (support lattice)
open Precision.Circuit.Board (available ordinary_room)
open Translation.Packet (packets mem_packets)
open Passive (Double)
open Shield.Frontier.Letter.Activation.Route.Trace (Quiet)
open Roster (Words)
open Parent (Entries)
variable (hv : v ≤ Subtype.val (scale F ℓ)*(1/2+δ))

variable [Fintype A]
    (d : Entries A F (Subtype.val (scale F ℓ)*(1/2+δ)) (Subtype.val (scale F ℓ)))
    {P : Finset (Finset Site)}
open Joining.Precision.Count (Connected)
set_option synthInstance.maxHeartbeats 160000

open Exterior (Reading)
open Initial.Place (Invariant)
variable {o : F.Tables}
  {Q : Space F (Subtype.val (scale F ℓ)*(1/2+δ)) (Subtype.val (scale F ℓ)) T →L[ℝ] ℝ}
  {f : Table.Map (Fiber F v (Subtype.val (scale F ℓ)) T)}
  {R : Shield.Frontier.Letter.Activation.Record.Reading
    (Precision.Seed.Mark F v (Subtype.val (scale F ℓ)) T)}
  {O : ContinuousMultilinearMap ℝ (fun _ : ↥T =>
    Space F ((Subtype.val (scale F ℓ))/2) (Subtype.val (scale F ℓ)) {0}) ℝ} {α : ℂ}

omit [Fintype A] in
theorem board_sum
    (hc : ∀ X, ∀ hX : X ⊆ T, Compatible (narrowRoom g l hv S.lower hX) (D X) (D T))
    (hd : ∀ X Y, ∀ ha : (lattice H).Apart X Y,
      Double (smaller (Board.active_room g ha) hv hv le_rfl le_rfl) (D X) (D Y) (D (X ∪ Y)))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0)
    (hq : Quiet (Shield.Frontier.Letter.Activation.Record.marked (D ∅)) (nullMark F v (r₀)))
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A),
      Summable fun n => ‖t^n • localRows D S e J W (placed g θ U) t Z c n‖)
    (he : ∀ X, ∀ hx : X ⊆ T, Connected H X →
      Direct.Stack.Same η (broad D S e J W (placed g θ U) t x hv X hx) (d X (subword hx x)))
    (hQ : Exterior.Reading η o Placement.empty Q) (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o η.width))
    (hf : Exterior.Reading η o Placement.empty ((N.eval _).flip f)) :
    (∑ X ∈ T.powerset, N.eval _ (Passive.project X ((Shield.Frontier.Letter.Activation.Record.marked (D T)).gathered
      (labelledSource S e J W (placed g θ U) t x) t)) f) =
    ∑ P : ↥(packets H (available H T ∅)), Q (Board.board g l η (empty_subset T) P.property
      (fun _ : Words A ∅ => Support.point η (Support.unit F (v₀) (r₀) ∅))
      d (reprice (le_refl u) (D T).room.le ∘ U) x) := by
  refine packet_sum g.geometry.positive.le T _ _ fun P => ?_
  rw [← physical_window hv hQ hf]
  exact physical_same g.protect hQ hi
    (board_term g l D S J U x W t e hv d P.property hc hd hn ht hq hs he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
