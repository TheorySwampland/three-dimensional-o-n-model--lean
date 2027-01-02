module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Deviation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Statement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Contrast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Add the changed signed reading to the actual clipped displacement on the same cylinder. -/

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

open Chain.Scale.Report (distance distance_nonneg)
open Chain.Scale.Report.Gain.Interior (sharp good discarded discarded_moment)

variable {d b : ℕ} {y : ℝ}

variable {κ : ℝ} {hκ : 0 < κ} [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]

def swap (p : Letters A) (G : Reverse.Row A s) : Reverse.Row A s :=
  Ray.clipped p q hq s + row hq p G

theorem swap_cost (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h₀ : Reverse.Cost q 2 a B (Ray.clipped p q hq s))
    {G : Reverse.Row A s} (h₁ : Reverse.Cost p k b C G)
    (hp : ∀ S x, 0 < entries p S x) :
    Reverse.Cost q (max 2 k) (max a (b+1)) (B+5*C) (swap hq p G) :=
  (h₀.mono hB (le_max_left ..) (le_max_left ..) le_rfl).add
    ((row_cost hp hq hk hC h₁).mono (by positivity) (le_max_right ..)
      (le_max_right ..) le_rfl)

include hp in
theorem swap_near {w : ℕ} {r : ℝ} (hk : 0 < k) (hd : 0 < d)
    (h : Chain.Scale.Report.distance (d*k) a p q ≤ y) (ht : Update.Clip.Contrast hp hq w r) (hr : 0 ≤ r)
    {G : Reverse.Row A s} (hG : Reverse.Cost p k b B G) (hB : 0 ≤ B)
    (hn : n ≤ s) {f : Test A n} (hf : ∀ x, |f x| ≤ 1) :
    |swap hq p G (lift hn f) -
      (G (lift hn f) + average hp n f - average hq n f)| ≤
        (4*3^d*B*y^d+r)*(1+(n:ℝ))^(max (b+1+a*d) w) := by
  have hy := (distance_nonneg (d*k) a p q).trans h
  have h₀ := row_near hp hq hk hd h hG hB hn hf
  have h₁ := ht.near s n hn f hf
  rw [Update.Clip.actual,LinearMap.add_apply,Update.Clip.average_lift] at h₁
  rw [swap,LinearMap.add_apply,add_mul]
  refine le_trans (le_of_eq (congrArg abs (show _ =
    (row hq p G (lift hn f) - G (lift hn f)) +
      (average hq n f + Ray.clipped p q hq s (lift hn f) - average hp n f) by abel))) ?_
  refine (abs_add_le _ _).trans ((add_le_add h₀ h₁).trans ?_)
  have hn₀ : 1 ≤ 1+(n:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₀ (le_max_left ..))
    (by positivity)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn₀ (le_max_right ..)) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
