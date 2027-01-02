module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Loss
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A higher contrast moment pays the combined error of all conditional increments on any bounded word. -/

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

include hp in
theorem alter_near (hk : 0 < k) (hd : 0 < d) (h : Chain.Scale.Report.distance (d*k) a p q ≤ y)
    {f : Test A n} (hf : ∀ x, |f x| ≤ 1) :
    normAt p k (alter hq p n f-f) ≤ 4*(1+(n:ℝ))*(3*((1+(n:ℝ))^a*y))^d := by
  have hy := (distance_nonneg (d*k) a p q).trans h
  have htwo {s : ℕ} (u v : Test A s) (hu : ∀ x, |u x| ≤ 1) (hv : ∀ x, |v x| ≤ 1) :
      ∀ x, |(u-v) x| ≤ 2 := fun x =>
    (abs_sub _ _).trans ((add_le_add (hu x) (hv x)).trans_eq (by norm_num))
  induction n with
  | zero =>
    have hc : ∀ x, |constant hq 0 f x| ≤ 1 := by
      intro x
      change |average hq 0 f| ≤ 1
      rw [average_apply]
      exact UniqueCFT.Report.Law.abs_mean_bound _ hf
    rw [alter_zero,show constant hq 0 f + gate q p 0 (f-constant hq 0 f) - f =
      gate q p 0 (f-constant hq 0 f) - (f-constant hq 0 f) by abel]
    exact (lost hp hk hd h zero_le_two (htwo f _ hf hc)).trans_eq (by ring)
  | succ n ih =>
    let f' := down hq n f
    let G := lift (Nat.le_succ n) f'
    have hc : ∀ x, |f' x| ≤ 1 := down_bound hq hf
    have hg : ∀ x, |G x| ≤ 1 := fun x => by rw [show G = lift (Nat.le_succ n) f' from rfl,lift_at]; exact hc _
    have hu := lost hp hk hd h zero_le_two (htwo f G hf hg)
    have hv := ih hc
    have he : alter hq p (n+1) f - f =
        lift (Nat.le_succ n) (alter hq p n f'-f') +
          (gate q p (n+1) (f-G) - (f-G)) := by
      rw [alter_succ,map_sub (lift (Nat.le_succ n))]
      unfold G f'
      abel
    rw [he]
    refine (Word.Fold.Potential.Posterior.Paid.norm_add p hk _ _).trans ?_
    rw [normAt_lift]
    refine (add_le_add hv hu).trans ?_
    have hx : (3*((1+(n:ℝ))^a*y))^d ≤ (3*((1+((n+1:ℕ):ℝ))^a*y))^d := by gcongr; omega
    exact (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity)) le_rfl).trans_eq
      (by push_cast; ring)

include hp in
theorem row_near (hk : 0 < k) (hd : 0 < d) (h : Chain.Scale.Report.distance (d*k) a p q ≤ y)
    {G : Reverse.Row A s} (hG : Reverse.Cost p k b B G) (hB : 0 ≤ B)
    (hn : n ≤ s) {f : Test A n} (hf : ∀ x, |f x| ≤ 1) :
    |row hq p G (lift hn f) - G (lift hn f)| ≤
      4*3^d*B*y^d*(1+(n:ℝ))^(b+1+a*d) := by
  rw [row_lift,← map_sub,← map_sub]
  refine (hG.bound _ _ _).trans ((mul_le_mul_of_nonneg_left
    (alter_near hp hq hk hd h hf) (by positivity)).trans_eq ?_)
  rw [pow_add,pow_succ,mul_pow,mul_pow,← pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
