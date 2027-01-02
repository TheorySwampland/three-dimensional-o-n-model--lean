module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Tower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Successive changes of the cylinder law cost only one power of the input radius. -/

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

include hp hq in
theorem alter_cost (hk : 0 < k) (f : Test A n) :
    normAt p k (alter hq p n f) ≤ (5+4*(n:ℝ))*normAt q k f := by
  induction n with
  | zero =>
    rw [alter_zero]
    refine (Word.Fold.Potential.Posterior.Paid.norm_add p hk _ _).trans ?_
    have he := (gate_cost hq hp hk (f-constant hq 0 f)).trans
      (mul_le_mul_of_nonneg_left (Reverse.normAt_sub q hk _ _) zero_le_two)
    push_cast
    linarith only [he,constant_contract (p := p) hq hk f,constant_contract (p := q) hq hk f]
  | succ n ih =>
    let v := down hq n f
    rw [alter_succ]
    refine (Word.Fold.Potential.Posterior.Paid.norm_add p hk _ _).trans ?_
    rw [normAt_lift]
    have hv : normAt q k v ≤ normAt q k f := down_contract hq f hk
    have h₁ := (ih v).trans (mul_le_mul_of_nonneg_left hv (by positivity))
    have h₂ := (gate_cost hq hp hk (f-lift (Nat.le_succ n) v)).trans
      (mul_le_mul_of_nonneg_left (Reverse.normAt_sub q hk _ _) zero_le_two)
    rw [normAt_lift] at h₂
    push_cast
    linarith only [h₁,h₂,hv]

def row (p : Letters A) (G : Reverse.Row A s) : Reverse.Row A s :=
  G.comp (alter hq p s)

theorem row_lift (G : Reverse.Row A s) (h : n ≤ s) (f : Test A n) :
    row hq p G (lift h f) = G (lift h (alter hq p n f)) :=
  congrArg G (alter_lift hq h f)

include hp in
theorem row_cost (hk : 0 < k) (hB : 0 ≤ B) {G : Reverse.Row A s}
    (h : Reverse.Cost p k a B G) :
    Reverse.Cost q k (a+1) (5*B) (row hq p G) := by
  refine ⟨?_,fun n hn f => ?_⟩
  · rw [row,LinearMap.comp_apply,alter_one,h.zero]
  rw [row_lift]
  refine (h.bound _ _ _).trans ((mul_le_mul_of_nonneg_left
    (alter_cost hp hq hk f) (by positivity)).trans ?_)
  rw [← mul_assoc,pow_succ]
  apply mul_le_mul_of_nonneg_right _ (normAt_nonneg ..)
  linarith only [mul_nonneg (mul_nonneg hB (show 0 ≤ (1+(n:ℝ))^a by positivity))
    (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
