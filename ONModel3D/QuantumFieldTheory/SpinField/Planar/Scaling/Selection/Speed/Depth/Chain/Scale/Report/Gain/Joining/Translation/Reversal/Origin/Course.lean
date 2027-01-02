module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Invoice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Pressed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Centering

/-! The measured half of the comparison is exactly the numerator of the physical course at the same word and the same observation. -/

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
open Scaling.Selection.Letter.Period.Magnetic
open Scaling.Selection.Letter.Period.Magnetic.Recovery (reprice)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course)
open Shield.Frontier.Letter.Activation.Record
open Shield.Frontier.Letter.Activation.Route.Trace (Quiet)
open Joining.Precision.Chart (valuation)
open Joining.Precision.Count (Connected)
open Initial.Place (Invariant)
open Register (lattice)
open Passive (Compatible Double)
open Roster (Words)
open Slot (scale)

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 160000

variable {H δ K : ℝ} {m n ℓ : ℕ} {θ b a : Wide} {T : Finset Site}
    {A E : Type} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Course F A m n u (scale F ℓ).val H δ)
    (D : ∀ X, Bare F v (scale F ℓ).val X C.η θ K)
    (S : Start.Source F v (scale F ℓ).val θ E)
    (J : Site → A → E →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : A → Slot.Mass F u)
    (W : Site → A → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (t : ℝ) (e : E) (hv : v ≤ (scale F ℓ).val*(1/2+δ))
    (o : F.Tables) (y : ℝ → Table.Map F.Tone) (hu : v ≤ 1)
    (ha : C.η.val < b.val) (hb : b.val < θ.val)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "g₀" => Course.scheme C
local notation "l₀" => Course.length C
local notation "η₀" => Course.η C
local notation "V₀" => placed (Course.scheme C) θ U

theorem course_word (x : Words A T)
    (hc : ∀ X, ∀ hX : X ⊆ T, Compatible (narrowRoom g₀ l₀ hv S.lower hX) (D X) (D T))
    (hd : ∀ X Y, ∀ h : (lattice H).Apart X Y,
      Double (smaller (Board.active_room g₀ h) hv hv le_rfl le_rfl) (D X) (D Y) (D (X ∪ Y)))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0)
    (hq : Quiet (Shield.Frontier.Letter.Activation.Record.marked (D ∅)) (nullMark F v (r₀)))
    (hs : ∀ (Z : Finset Site) (c : ↥Z → A), Summable fun n => ‖t^n • localRows D S e J W V₀ t Z c n‖)
    (hz : C.W = reprice (le_refl u) (D T).room.le ∘ U)
    (he : ∀ X, X ⊆ T → Connected H X → ∀ c : Words A X,
      Direct.Stack.Same (η₀) (window hv (activity (D X) S J W V₀ t e c)) (C.d 0 X c))
    (hQ : Exterior.Reading (η₀) (F.put o (η₀).width (y t)) Placement.empty (C.Q T))
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos (F.put o (η₀).width (y t)) (η₀).width))
    (hf : Exterior.Reading (η₀) (F.put o (η₀).width (y t)) Placement.empty
      ((N.eval _).flip (onChart (g₀).protect hu (r₀) T (η₀) (η₀) o y t)))
    (hr : Summable fun n =>
      ‖t^n • ((Shield.Frontier.Letter.Activation.Record.marked (D T)).tighten ha hb).reverse (labelledSource S e J W V₀ t x) n‖) :
    C.numerator T x = N.eval _ (pressed (D T) S e J W V₀ t x ha hb)
      (markedChart (g₀).protect hu o y (r₀) T (η₀) b t) := by
  have h := board_sum g₀ l₀ D S J U x W t e hv (C.d 0) hc hd hn ht hq hs
    (fun X hx hX => he X hx hX _) hQ hi hf
  rw [pressed_board (D T) S e J W V₀ t x (g₀).protect hu o y ha hb (hn T) hr,
    markedChart,projected_gathered (D T) S e J W V₀ t x (hs T x),Course.numerator,hz]
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
