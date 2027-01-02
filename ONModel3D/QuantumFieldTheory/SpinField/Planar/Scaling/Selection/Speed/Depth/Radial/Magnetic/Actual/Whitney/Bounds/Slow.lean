module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Sharp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed number of moments pays for all coefficient and translation losses on the slowly growing panels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds

open Filter Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Meet.Taylor (table kernel)
open Meet.Reading.Orbit.Insertion (Degree)
open Critical.Cut (box_subset)
open Actual.Update (Layers)
open Actual.Update.Ring
open Real (exp)
open scoped Classical

variable {A U Z : Type} {m N r k d s n : ℕ} {P : Precision} {δ D : ℝ}
    {H V W : Layers A}

open Scope (Panel pay)
open Meet (PositiveScale)
open Meet.Taylor (slow_add slow_const slow_pow)
open Meet.Green (Slow)

variable {I : Type} {l : Filter I} {y : I → ℝ} {S : I → ℕ} {a b : ℕ}

theorem slow_price (hy : PositiveScale l y) (hs : Panel l y S) (m : ℕ) :
    Slow l y (fun i => price m (combine (S i) m) (S i)) := by
  simp only [price,Nat.cast_add,Nat.cast_one]
  exact slow_add (Scope.radius_cost hy (hs.combined hy m).slow 8 4)
    ((slow_const hy _).mul (slow_add hs.slow (slow_const hy 1)))

theorem lost_price (hy : PositiveScale l y) (hs : Panel l y S) (m a d : ℕ) :
    ∀ᶠ i in l, 2*(3*((1+(combine (S i) m:ℝ))^a*y i))^(d+1) ≤ y i^d := by
  have ht := slow_pow hy (Scope.radius_cost hy (hs.combined hy m).slow 3 a) (d+1)
  filter_upwards [pay hy ((slow_const hy 2).mul ht) (Nat.lt_succ_self d)] with i hi
  rw [← mul_assoc (3:ℝ),mul_pow,← mul_assoc]
  exact hi

theorem sharp_price (hy : PositiveScale l y) (hs : Panel l y S) (m a d k : ℕ) :
    ∀ᶠ i in l, price m (combine (S i) m) (S i) * (4*3^((d+2)*k)) *
      ((1+(combine (S i) m:ℝ))^a*y i)^(d+2) ≤ y i^(d+1) := by
  have ht := slow_pow hy (slow_add (slow_const hy 1) (hs.combined hy m).slow) a
  have hp := (slow_price hy hs m).mul (slow_const hy (4*3^((d+2)*k)))
  filter_upwards [pay hy (hp.mul (slow_pow hy ht (d+2))) (Nat.lt_succ_self (d+1))] with i hi
  rw [mul_pow _ (y i),← mul_assoc]
  exact hi

theorem small_energy (hy : PositiveScale l y) (hs : Panel l y S) {j : ℕ} (hj : 2 < j) :
    ∀ᶠ i in l, 8*y i^j*(1+(S i:ℝ))^3 ≤ y i^2 := by
  filter_upwards [Scope.cost_le hy hs.slow 8 3 hj] with i hi
  rwa [mul_right_comm]

theorem small_center (hy : PositiveScale l y) (hs : Panel l y S) (m : ℕ) :
    ∀ᶠ i in l, (box m).card*(((S i+1:ℕ):ℝ)*y i^5) ≤ y i^2 := by
  have ht := (slow_const hy ((box m).card:ℝ)).mul (slow_add hs.slow (slow_const hy 1))
  filter_upwards [pay hy ht (by decide : 2 < 5)] with i hi
  rw [Nat.cast_add,Nat.cast_one,← mul_assoc]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds
end
