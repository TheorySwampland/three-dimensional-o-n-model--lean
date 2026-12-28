module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit.Vacuum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Removal.Erase

/-! Jump rates between the uncontracted vertices are unchanged.
The unused copies of the target vertices are isolated, so no
positive word arriving from outside can enter such a copy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge Chain
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot)
open Current.Twist.Row.Removal.Erase (finish_map)
open scoped ENNReal

variable {V E : Type} [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (H : Finset V) {x : V}

private theorem root_eq (a b : V) : oneRoot H a = some b ↔ a = b ∧ b ∉ H := by
  by_cases h : a ∈ H
  · simp [oneRoot, h]
    rintro rfl
    exact h
  simp [oneRoot, h]
  rintro rfl
  exact h

theorem jump (hx : x ∉ H) (y : V) :
    (wire g H).jump (some x) (some y) = if y ∉ H then g.jump x y else 0 := by
  have ht (d : StatisticalMechanics.PhaseDiagram.XY.Current.Arrow E) :
      (wire g H).tail d = oneRoot H (g.tail d) := by
    simp only [wire, identify, Graph.tail, Function.comp_apply]
    split <;> rfl
  have hh (d : StatisticalMechanics.PhaseDiagram.XY.Current.Arrow E) :
      (wire g H).head d = oneRoot H (g.head d) := by
    simp only [wire, identify, Graph.head, Function.comp_apply]
    split <;> rfl
  by_cases hy : y ∈ H <;>
    simp [Graph.jump, ht, hh, root_eq, hx, hy, show (wire g H).coupling = g.coupling from rfl]

theorem rate (hx : x ∉ H) (w : List V) :
    Chain.rate (wire g H) (some x) (w.map some) =
      if ∀ i ∈ w, i ∉ H then Chain.rate g x w else 0 := by
  induction w generalizing x with
  | nil => simp [Chain.rate]
  | cons y w ih =>
    rw [List.map_cons, Chain.rate, jump g H hx, Chain.rate]
    by_cases hy : y ∈ H
    · simp [hy]
    rw [ih hy]
    by_cases hw : ∀ i ∈ w, i ∉ H <;> simp [hy, hw]

theorem bare (hx : x ∉ H) (y : V) (w : List V) :
    Chain.bare (wire g H) (some x) (some y) (w.map some) =
      if ∀ i ∈ w, i ∉ H then Chain.bare g x y w else 0 := by
  cases w with
  | nil => simp [Chain.bare]
  | cons z w =>
    rw [List.map_cons, Chain.bare, finish_map, Chain.bare]
    by_cases he : z = x
    · subst z
      rw [rate g H hx]
      by_cases hv : finish x w = y <;> simp [hv, hx]
    simp [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
