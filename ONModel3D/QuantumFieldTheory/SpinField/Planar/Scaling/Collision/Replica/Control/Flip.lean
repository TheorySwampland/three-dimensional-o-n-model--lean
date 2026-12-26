module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Flip.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control.Opposite.Core

/-! Put the two marked legs on the independent leaf of the star.
Their opposite charges incur one factor H, even at a repeated vertex.
External legs on different sheets use the cross-layer estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control

open NonGaussian.Bridge
open Replica.Star (Node layers star layers_single_ne layers_same_ne)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {g : Graph I E}
    {v w : I → ℝ} {hv : 0 ≤ v} {hw : 0 ≤ w} {R : Units I} {L u : ℝ}
    {d : ℕ} {p n s t : I → ℕ}

theorem flippedTerm (h : Control g v w hv hw R L u) (hf : R.Fits v w d p n s t)
    {i j : I} (hi : w i ≠ 0) (hj : w j ≠ 0) :
    R.Opposite v p n s t (Truncate.flippedTerm g v w hv hw i j)
      (budget g v w d * R.a i * R.b j * R.H i j) := by
  refine h.opposite_of_weighted hf hi hj _ ?_
  intro p' n' s' t' α hα hp
  have bound (x y : Node × I)
      (hx : layers p' t' (Pi.single i 1) x ≠ 0) (hy : layers n' s' (Pi.single j 1) y ≠ 0) :
      response (star g v w hv hw) 1 x y ≤ α x.2 * R.b y.2 := by
    rcases hp x.2 y.2 (layers_single_ne hx) (layers_single_ne hy) with hb | ⟨hb, hc, hn⟩
    · exact (h.triple x y).trans hb
    refine (h.between_star x y ?_ hc).trans hb
    intro he
    apply hn
    rcases layers_same_ne hx hy he with h₀ | ⟨ht, hs⟩ | ⟨hk, hl⟩
    · exact .inl h₀
    · exact .inr ⟨.inl ht, .inl hs⟩
    · exact .inr ⟨.inr (by_contra fun e => hk (Pi.single_eq_of_ne e _)),
        .inr (by_contra fun e => hl (Pi.single_eq_of_ne e _))⟩
  have hr := Weight.reading_le g v w hv hw (fun x => α x.2) (fun x => R.b x.2)
    (fun x => hα x.2) (fun x => R.hb x.2) p' n' s' t' (Pi.single j 1) (Pi.single i 1) bound
  simpa only [Truncate.flippedTerm, Group.total_single, Weight.prod_single] using hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Control
