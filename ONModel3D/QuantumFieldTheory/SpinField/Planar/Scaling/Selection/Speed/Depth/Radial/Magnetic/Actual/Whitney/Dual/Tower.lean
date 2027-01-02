module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Guard
import Mathlib.Tactic.Linarith

/-! Preserve constants exactly and change each successive conditional increment on its own atom box. This gives compatible changes on every subbox. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual

open Filter Finset Reference
open Meet.Reading (positive project record)
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Chain.Scale.Report.Gain (mean_lift)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment Image expect_bound)
open Reverse (Test lift lift_lift normAt normAt_bound normAt_lift normAt_power normAt_nonneg)
open Update (average average_apply)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    {n s k a : ℕ} {B C D : ℝ}

def alter (p : Letters A) : ∀ n, Module.End ℝ (Test A n)
  | 0 => constant hq 0 + (gate q p 0).comp (LinearMap.id - constant hq 0)
  | n+1 =>
    let prior := (lift (A := A) (Nat.le_succ n)).comp (down hq n)
    (lift (Nat.le_succ n)).comp ((alter p n).comp (down hq n)) +
      (gate q p (n+1)).comp (LinearMap.id - prior)

theorem alter_zero (f : Test A 0) :
    alter hq p 0 f = constant hq 0 f + gate q p 0 (f - constant hq 0 f) := rfl

theorem alter_succ (f : Test A (n+1)) :
    alter hq p (n+1) f =
      lift (Nat.le_succ n) (alter hq p n (down hq n f)) +
      gate q p (n+1) (f - lift (Nat.le_succ n) (down hq n f)) := by
  simp only [alter,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]

theorem alter_lift (h : n ≤ s) (f : Test A n) :
    alter hq p s (lift h f) = lift h (alter hq p n f) := by
  induction s, h using Nat.le_induction with
  | base => rfl
  | succ s h ih =>
    rw [← lift_lift h (Nat.le_succ s),alter_succ,down_lift,ih,sub_self,map_zero,add_zero]
    rfl

theorem alter_one (n : ℕ) : alter hq p n 1 = 1 := by
  have h₀ : constant hq 0 1 = 1 := by
    funext x
    change average hq 0 1 = 1
    rw [average_apply]
    exact UniqueCFT.Report.Law.mean_const _ _
  have h : alter hq p 0 1 = 1 := by rw [alter_zero,h₀,sub_self,map_zero,add_zero]
  exact (alter_lift hq (p := p) (Nat.zero_le n) 1).trans (congrArg _ h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
