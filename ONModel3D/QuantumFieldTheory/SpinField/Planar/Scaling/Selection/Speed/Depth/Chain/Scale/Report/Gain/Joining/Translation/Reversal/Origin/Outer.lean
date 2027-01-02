module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.PassiveWord
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.ExpansionRoom

/-! On the reduced first window, each projected row still has room for the entire unchanged complement. Only the active piece is enlarged afterwards. -/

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

include g l in
theorem exteriorRoom (hX : X ⊆ T) :
    RoomFor (r₀) (v₀) ((r₀)*u) (v₀) X (T \ X) T :=
  ordinary_room g l hX sdiff_subset (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)

include g l hv in
theorem narrowRoom (hr : (r₀)/2 ≤ v) (hX : X ⊆ T) :
    RoomFor (r₀) v ((r₀)*u) v X (T \ X) T :=
  smaller (exteriorRoom g l hX) hv le_rfl le_rfl
    (((mul_le_mul_of_nonneg_left g.small.le (scale F ℓ).property.le).trans_eq
      (mul_one_div ..)).trans hr)

theorem wide_cut (hX : X ⊆ T)
    (hc : Compatible (narrowRoom g l hv S.lower hX) (D X) (D T))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0)
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A),
      Summable fun n => ‖t^n • localRows D S e J W (placed g θ U) t Z c n‖) :
    Direct.Stack.Same η (window hv (Passive.project X ((Shield.Frontier.Letter.Activation.Record.marked (D T)).gathered
      (labelledSource S e J W (placed g θ U) t x) t)))
      ((exteriorRoom g l hX).glue η (broad D S e J W (placed g θ U) t x hv X hX)
        (Precision.Raise.idle g η l.small l.lattice
          (reprice (le_refl u) (D T).room.le ∘ U) (T \ X) (outsideWord sdiff_subset x))) := by
  have he := same_window hv (word_cut g l D S J U x W t e _ hc hn ht hs)
  rw [window_passive _ (exteriorRoom g l hX) hv] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
