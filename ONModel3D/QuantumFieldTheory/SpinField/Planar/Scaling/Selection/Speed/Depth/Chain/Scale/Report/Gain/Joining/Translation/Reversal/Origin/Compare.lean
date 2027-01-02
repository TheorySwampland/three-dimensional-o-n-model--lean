module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Course

/-! Present both actual readings on one common signed inverse row. Both radii are independent of the size of the chart. -/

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

variable {K₁ K₂ L : ℝ}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥T =>
       Space F ((scale F ℓ).val/2) (scale F ℓ).val {0}) ℝ}

theorem compare_word
    (hc : ∀ X, ∀ hX : X ⊆ T, Compatible (narrowRoom g₀ l₀ hv S.lower hX) (D X) (D T))
    (hd : ∀ X Y, ∀ h : (lattice H).Apart X Y,
      Double (smaller (Board.active_room g₀ h) hv hv le_rfl le_rfl) (D X) (D Y) (D (X ∪ Y)))
    (hn : ∀ Z, (D Z).Natural) (ht : t ≠ 0)
    (hq : Quiet (Shield.Frontier.Letter.Activation.Record.marked (D ∅)) (nullMark F v (r₀)))
    (hz : C.W = reprice (le_refl u) (D T).room.le ∘ U)
    (he : ∀ X, X ⊆ T → Connected H X → ∀ c : Words A X,
      Direct.Stack.Same (η₀) (window hv (activity (D X) S J W V₀ t e c)) (C.d 0 X c))
    (hQ : Exterior.Reading (η₀) (F.put o (η₀).width (y t)) Placement.empty (C.Q T))
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos (F.put o (η₀).width (y t)) (η₀).width))
    (hf : Exterior.Reading (η₀) (F.put o (η₀).width (y t)) Placement.empty
      ((N.eval _).flip (onChart (g₀).protect hu (r₀) T (η₀) (η₀) o y t)))
    (hT : T.Nonempty) (ho : Displays θ (onChart (g₀).protect hu (r₀) T (η₀) θ o y 0) O)
    (hR : Rows S J W V₀ K₁ K₂ t)
    (hK : allowance θ (K₁+K₂) ≤ K) (hv₀ : ‖e‖ ≤ L * ‖t‖)
    (hs₁ : wordRate (η₀) θ K L * |t| ≤ 1/2) (hs₂ : wordRate b θ K L * |t| ≤ 1/2)
    (h₀ : (η₀).val < a.val) (h₁ : a.val < b.val)
    (hs₃ : Real.exp (2 * Shield.Frontier.Letter.Activation.Record.charge K 1 a b * |t|) ≤ 3/2) :
    let G := fun (i : ↥T) z => V₀ i.val z + augmented J W V₀ t i.val z (t,e)
    let m₀ := fun x : Words A T => pressed (D T) S e J W V₀ t x ha hb
    let P := predicted (D T) (g₀).protect hu o y b t
    let Q := markedChart (g₀).protect hu o y (r₀) T (η₀) b t
    (∀ x, O (fun i => G i (x i)) = N.eval _ (m₀ x) P) ∧
      ∀ x, C.numerator T x = N.eval _ (m₀ x) Q := by
  have hs := fun (Z : Finset Site) (c : ↥Z → A) => all_rows D S e J W V₀ t c hR hK hv₀ hs₁ ht hq
  have hr := fun x : Words A T =>
    pressed_summable (D T) S e J W V₀ t x ha hb hR hT hK hv₀ hs₂ ht
  exact ⟨fun x => pressed_chart (D T) S e J W V₀ t x (g₀).protect hu o y ha hb
      (hn T) ho ht (hr x) h₀ h₁ hs₃,
    fun x => course_word C D S J U W t e hv o y hu ha hb x hc hd hn ht hq hs hz he
      hQ hi hf (hr x)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin
end
