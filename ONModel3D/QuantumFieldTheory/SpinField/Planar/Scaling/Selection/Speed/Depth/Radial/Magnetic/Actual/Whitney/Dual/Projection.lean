module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Extensive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Fibre
import Mathlib.Tactic.Positivity

/-! Project a larger word to the preceding radius under the reference law. The projection fixes smaller tests and contracts every finite moment. -/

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

open Chain.Scale.Report.Gain.Carrier.Balance hiding expect
open Chain.Scale.Report.Gain.Carrier

def extension (x : Word A n) : Word A (n+1) :=
  fun i => if hi : i.val ∈ box n then x ⟨i.val,hi⟩ else Classical.arbitrary A

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem extend (x : Word A n) : extract (Nat.le_succ n) (extension x) = x := by
  funext i
  exact dite_eq_left i.property

def down (n : ℕ) : Test A (n+1) →ₗ[ℝ] Test A n where
  toFun f x := Balance.expect (table q hq (box (n+1))) (extract (Nat.le_succ n)) f (extension x)
  map_add' f g := funext fun x => expect_add _ _ f g (extension x)
  map_smul' c f := by
    funext x
    exact (Balance.slice (table q hq (box (n+1))) (extract (Nat.le_succ n)) (extension x)).mean_const_mul c (fun y => f y.val)

omit [Nonempty A] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem lift_at (h : n ≤ s) (f : Test A n) (x : Word A s) : lift h f x = f (extract h x) := rfl

theorem down_at (f : Test A (n+1)) (x : Word A n) :
    down hq n f x =
      Balance.expect (table q hq (box (n+1))) (extract (Nat.le_succ n)) f (extension x) := by
  simp only [down,LinearMap.coe_mk,AddHom.coe_mk]

theorem down_eq (f : Test A (n+1)) :
    lift (Nat.le_succ n) (down hq n f) =
      Balance.expect (table q hq (box (n+1))) (extract (Nat.le_succ n)) f := by
  funext x
  rw [lift_at,down_at]
  exact sees_expect (table q hq (box (n+1))) (extract (Nat.le_succ n)) f (extend (extract (Nat.le_succ n) x))

theorem down_lift (f : Test A n) : down hq n (lift (Nat.le_succ n) f) = f := by
  funext x
  rw [down_at]
  refine (expect_known (table q hq (box (n+1))) (u := extract (Nat.le_succ n)) (f := lift (Nat.le_succ n) f)
    (fun _ _ he => by rw [lift_at,lift_at,he]) (extension x)).trans ?_
  rw [lift_at,extend]

theorem down_contract (f : Test A (n+1)) (hk : 0 < k) :
    normAt q k (down hq n f) ≤ normAt q k f := by
  rw [← normAt_lift q k (Nat.le_succ n),down_eq]
  exact (Update.Ring.moment_iff hq hk _).mp
    (((Update.Ring.moment_iff hq hk f).mpr le_rfl).post hk _)

theorem down_bound {f : Test A (n+1)} (hf : ∀ x, |f x| ≤ B) (x : Word A n) :
    |down hq n f x| ≤ B := by
  rw [down_at]
  exact expect_bound (table q hq (box (n+1))) (extract (Nat.le_succ n)) hf (extension x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
