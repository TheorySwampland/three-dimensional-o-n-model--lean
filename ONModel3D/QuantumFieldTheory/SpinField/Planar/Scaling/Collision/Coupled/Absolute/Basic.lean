module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Definition

/-! Replacing every dose by its absolute value does not change the
cost or geometry of any layer. The operation commutes with adding a
layer if the new dose is changed at the same time. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Collision.Ring (Stack)
open Collision.Evolution (Fits Band Budget)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem Ring.Stack.absolute_total (S : Stack) (M : ℝ) : S.absolute.total M = S.total M := by
  simp only [Stack.total, Stack.absolute, Ring.cost, abs_abs]
  rfl

theorem Evolution.Fits.absolute (h : Fits Q A S) : Fits Q A S.absolute := by
  have hp := h.strong
  refine ⟨⟨⟨hp.profile, hp.apart, hp.order, ?_, ?_, hp.leak, hp.tiny⟩,
    ?_, hp.tiny_pair⟩, h.safe⟩
  · simpa only [Stack.absolute, Ring.cost, abs_abs] using hp.small
  · exact (S.absolute_total Q.M).trans_le hp.bound
  · simpa only [Stack.absolute, Ring.cost, abs_abs] using hp.small_pair

namespace Coupled

theorem use_add (p : Bool) (S : Stack) (e : Bool) (Δ t r : ℝ) :
    useStack p (Evolution.add S e Δ t r) = Evolution.add (useStack p S) e Δ (time p t) r := by
  cases p
  · rfl
  · simp only [useStack, time, ↓reduceIte, Evolution.add, Stack.absolute, Stack.push]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

theorem use_total (p : Bool) (S : Stack) (M : ℝ) : (useStack p S).total M = S.total M := by
  cases p
  · rfl
  · exact S.absolute_total M

theorem use_fits (h : Fits Q A S) (p : Bool) : Fits Q A (useStack p S) := by
  cases p
  · exact h
  · exact h.absolute

theorem time_abs (p : Bool) (t : ℝ) : |time p t| = |t| := by
  cases p <;> simp [time]

end Coupled
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
