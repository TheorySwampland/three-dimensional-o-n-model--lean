module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Terminal.Blank

/-! Sum the actual unobserved letters on the complement using their original order and the exact vacuum identity at the source width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space point unit)
open Acceleration.Start (Source)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Direct.Stack (Symmetric)
open Joining.Translation.Reversal.Origin (subword outsideWord labelled_cut narrowRoom)
open Scaling.Selection.Letter.Period.Magnetic.Report (vacuum)
open Network.Flow.Slot (scale)
open Route.Trace (enlarge measurable_enlarge)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v H δ : ℝ} {m n ℓ : ℕ}
    {X V : Finset Site} {η θ a : Wide} {B : ℝ}
    (g : Acceleration.Cluster.Scheme F u (scale F ℓ).val H δ m n)
    (l : Calibration.Parent.Length F u (scale F ℓ).val δ)
    (D : ∀ X, Bare F v (scale F ℓ).val X η θ B)
    {A J₀ : Type} [Fintype A] [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source F v (scale F ℓ).val θ J₀) (d₀ : J₀)
    (J : Site → A → J₀ →L[ℝ] Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (U : Site → A → Space F ((scale F ℓ).val/2) (scale F ℓ).val {0})
    (W : A → Slot.Mass F u) (t : ℝ)
    (ha : η.val < a.val) (hb : a.val < θ.val)

local notation "r₀" => Subtype.val (scale F ℓ)
local notation "M₀" => Origin.placed g θ W
local notation "D₀" => fun X => tighten (marked (D X)) ha hb
local notation "P₀" => labelledSource L d₀ J U (M₀) t
local notation "Q₀" => fun y => Precision.Raise.idle g θ l.small l.lattice W (V \ X) y

variable (hv : v ≤ (scale F ℓ).val * (1/2+δ)) (hX : X ⊆ V)
    (hW : ∑ w, W w = Scaling.Selection.Letter.Period.Magnetic.Report.vacuum F u θ)
    (hc : Passive.Compatible (narrowRoom g l hv L.lower hX) (D X) (D V))
    (hd : ∀ Y, (D Y).Natural)
    (f : Reading (Fiber F v (scale F ℓ).val V)) (hf : ∀ i, Symmetric a (f a i))

set_option maxHeartbeats 1900000

omit [Fintype A] in
theorem letter_source (x : ↥X → A) (y : Fin (V \ X).card → A) (k : ℕ) :
    Passive.Accord (narrowRoom g l hv L.lower hX) θ (P₀ x k) (Q₀ y)
      (P₀ ((colors hX).symm (x,y)) k) := by
  let z := (colors hX).symm (x,y)
  have he : subword hX z = x := congrArg Prod.fst ((colors hX).apply_symm_apply (x,y))
  have he' : outsideWord sdiff_subset z = y :=
    congrArg Prod.snd ((colors hX).apply_symm_apply (x,y))
  have hp := labelled_cut g l L J W z (narrowRoom g l hv L.lower hX) U t d₀ k
  rw [he,he'] at hp
  exact hp

include hv hW hc hd hf

theorem letter_sum (x : ↥X → A) (j : ℕ) :
    (∑ y, remainder (D₀ V) (screened X f) (P₀ ((colors hX).symm (x,y))) t j) =
      remainder (D₀ X) (clipped hX f) (P₀ x) t j := by
  exact fold_remainder ha hb hc (hd X) (hd V) (letter_source g l L d₀ J U W t hv hX x)
    (Precision.Circuit.Board.idle_empty g l θ W (V \ X) hW) hf t j

theorem weighted (p : (↥X → A) → ℝ) (j : ℕ) :
    (∑ w, remainder (D₀ V) (screened X f) (P₀ w) t j * p (subword hX w)) =
      ∑ x, remainder (D₀ X) (clipped hX f) (P₀ x) t j * p x := by
  rw [regroup]
  refine sum_congr rfl fun x _ => ?_
  rw [letter_sum g l D L d₀ J U W t ha hb hv hX hW hc hd f hf]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
