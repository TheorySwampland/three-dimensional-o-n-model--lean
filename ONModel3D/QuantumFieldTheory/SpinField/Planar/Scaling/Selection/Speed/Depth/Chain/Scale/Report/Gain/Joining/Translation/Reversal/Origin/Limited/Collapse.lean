module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Letters

/-! Replace a screened history by its genuine smaller-domain inverse history. The observation is still the restriction of the large-domain reading. -/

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

def retain (hX : X ⊆ V) (f : Reading (Fiber F v (scale F ℓ).val V)) : Reading (Mark F v r₀ X) :=
  fun a j => N.pre Prod.snd measurable_snd
    (N.pre (enlarge hX) (measurable_enlarge hX) (f a j))

include hv hW hc hd hf in
theorem collapse (p : (↥X → A) → ℝ) (j : ℕ) :
    (∑ w, remainder (D₀ V) (screened X f) (P₀ w) t j * p (subword hX w)) =
      ∑ x, remainder (D₀ X) (retain hX f) (P₀ x) t j * p x := by
  rw [weighted g l D L d₀ J U W t ha hb hv hX hW hc hd f hf]
  refine sum_congr rfl fun x _ => congrArg (· * p x) ?_
  refine narrow_cost ha hb L d₀ J U (M₀) t x (D X) (fun l k i q => ?_) j
  exact inner_mask ha hb L d₀ J U (M₀) t x (D X) l k i
    (N.pre (enlarge hX) (measurable_enlarge hX) (f a q))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
