module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Amplify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Layer

/-! Read the attachment history after each set of occupied initial
cells has been fixed. All geometries in one estimate share a single
budget for the later layers. Their registers may differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)
open Precision (Layer remaining)

namespace Initial

variable {X : Type} {B r y x z : ℝ} {n D : ℕ}

structure Truncation (X : Type) (B r : ℝ) (D n : ℕ) (x z : ℝ) where
  grid : Mesh X
  capacity : grid.Capacity D
  near : Finset X
  count : near.card ≤ n
  height : ℕ
  width : ℕ
  rate : ℕ → ℝ
  nonneg : ∀ j, 0 ≤ rate j
  limit : ℕ
  f : ℕ → ℕ → ℕ → Finset X → ℝ
  g : ℕ → ℕ → ℕ → Finset X → ℝ
  nonempty : ∀ u v l, ∀ V ∈ grid.cells.powerset,
    Attached (fun x => grid.ball (grid.center x)) (grid.around near) V →
    f u v l V = 0 ∨ (1 ≤ u+v+l ∧ V.card ≤ v+l ∧
      |f u v l V| * exp V.card ≤ degree n u v l V.card r ∧
      ∃ (R : Register X) (w : ℝ), R.count height 0 ≤ n+V.card ∧
        Layer B width height rate 0 R (g u v l V) w)
  start : Register X
  stops : start.count height 0 ≤ n
  vacuum : ℝ
  empty : Layer B width height rate 0 start vacuum z
  sum : x = vacuum + total (fun x => grid.ball (grid.center x)) (grid.around near)
    grid.cells limit (fun u v l V => f u v l V * g u v l V)

namespace Truncation

variable (T : Truncation X B r D n x z)

def cost (y : ℝ) := remaining T.width y T.rate 0 T.height

theorem error (hy : 1 ≤ y) (hr : 0 ≤ r) (hs : multiplier*(y*r) ≤ 1)
    (hl : exp (2*(multiplier*(y*r))*D) ≤ 2) (hB : 0 ≤ B) (ht : T.cost y ≤ 1) :
    y * |x-z| ≤ 9 * B * exp ((initialRate (y*r) D + T.cost y)*n) := by
  have hy' := zero_le_one.trans hy
  refine amplify (S := T.grid.cells) (R := T.grid.around T.near)
    (E := fun x => T.grid.ball (T.grid.center x)) hy hr hs hl
    (fun _ _ => T.grid.ball_bound T.capacity _)
    ((T.grid.area T.capacity T.near).trans (Nat.mul_le_mul_left D T.count))
    hB ht T.limit T.f T.g ?_ T.sum (T.empty.stopped T.nonneg hy' ht T.stops)
  intro u v l V hV ha
  rcases T.nonempty u v l V hV ha with h|⟨h₁,h₂,h₃,R,w,hR,h⟩
  · exact Or.inl h
  exact Or.inr ⟨h₁,h₂,h₃,w,h.stopped T.nonneg hy' ht hR⟩

end Truncation

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
