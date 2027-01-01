module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Quiet

/-! The full and clipped expansions have the same empty coefficient and no higher term on the vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty price_empty)
open Activation.Record (activation vacuum)
open Precision.Shuffle (advance splitAt)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ} {η θ : Wide}
    {B : ℝ} {X : Finset Site} {D : Record F W η θ B X}
    {n l k j : ℕ} {x : ℕ → N W} {w : W}

variable {sites₀ : W → Finset Site}

theorem Quiet.constant (h : Quiet D w)
    (he : D.graph w = empty) (h₀ : sites₀ w = ∅) (hs : Measurable sites₀)
    (hx : x 0 = vacuum θ w) (hx' : ∀ l, x (l+1) = 0) (n : ℕ) :
    D.activation x sites₀ hs ∅ n = if n = 0 then vacuum η w else 0 := by
  have hx₀ : x 0 = D.atom θ w := by rw [hx,Record.atom,he,price_empty]; rfl
  unfold Record.activation
  split
  · subst n
    rw [reverse_zero D hx₀,Record.atom,he,price_empty,Record.part,
      map_smul,N.push_dirac,ite_eq_left h₀,one_smul]
    rfl
  rw [h.reverse hx₀ hx' (Nat.pos_of_ne_zero ‹_›),map_zero]

variable {E : Record F W η θ B ∅} {y : ℕ → N W}

theorem constant (hs : Measurable sites₀)
    (scope : Record.Scope D E sites₀ sites₀ id ∅) (hd : D.closed) (he : E.closed)
    (h : Quiet E w) (h₀ : E.graph w = empty) (h₁ : sites₀ w = ∅)
    (ha : ∀ l, Record.Equivalent sites₀ ∅ id measurable_id (x l) (y l))
    (hy : y 0 = vacuum θ w) (hy' : ∀ l, y (l+1) = 0) (n : ℕ) :
    D.activation x sites₀ hs ∅ n = if n = 0 then vacuum η w else 0 := by
  rw [scope.project ha hd he hs hs,N.reindex_id,h.constant h₀ h₁ hs hy hy']

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
