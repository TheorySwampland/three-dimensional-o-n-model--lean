module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Overlap.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Price
import Mathlib.Tactic.Positivity

/-! Keep a cylinder only where both true masses are within a factor of two, and price the output under the second law. -/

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

open Chain.Scale.Report.Gain.Interior (good sharp sharp_moment)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)

def gate (p q : Letters A) (n : ℕ) : Module.End ℝ (Test A n) where
  toFun f := sharp p q (box n) f
  map_add' f g := by
    funext x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box n) x <;> simp [sharp,h]
  map_smul' c f := by
    funext x
    by_cases h : Chain.Scale.Report.Gain.Interior.good p q (box n) x <;> simp [sharp,h]

omit [Nonempty A] [Fintype A] [MeasurableSingletonClass A] in
theorem gate_sup (p q : Letters A) {f : Test A n} (hB : 0 ≤ B) (hf : ∀ x, |f x| ≤ B)
    (x : Word A n) : |gate p q n f x| ≤ B := by
  change |sharp p q (box n) f x| ≤ _
  rw [sharp]
  split
  · exact hf _
  rwa [abs_zero]

include hp hq in
omit [Nonempty A] in
theorem gate_cost (hk : 0 < k) (f : Test A n) :
    normAt q k (gate p q n f) ≤ 2*normAt p k f := by
  refine (pow_le_pow_iff_left₀ (normAt_nonneg ..)
    (mul_nonneg zero_le_two (normAt_nonneg ..)) hk.ne').mp ?_
  rw [mul_pow,normAt_power hq hk,normAt_power hp hk]
  exact (sharp_moment hp hq (box n) hk f).trans
    (mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two hk.ne')
      (UniqueCFT.Report.Law.mean_nonneg _ (fun _ => pow_nonneg (abs_nonneg _) _)))

def constant (n : ℕ) : Module.End ℝ (Test A n) where
  toFun f _ := average hq n f
  map_add' f g := funext fun _ => map_add (average hq n) f g
  map_smul' c f := funext fun _ => map_smul (average hq n) c f

omit [Nonempty A] in
theorem constant_contract (hk : 0 < k) (f : Test A n) :
    normAt p k (constant hq n f) ≤ normAt q k f := by
  have h := Update.Power.average_priced hq n hk n le_rfl f
  rw [Reverse.lift_self,pow_zero,one_mul,one_mul] at h
  exact normAt_bound p _ (normAt_nonneg ..) fun _ => h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Dual
end
