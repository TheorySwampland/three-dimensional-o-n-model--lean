module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Scope.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Bounds.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pay for the final change from individual layer windows to the selected common panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column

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

open Meet.Reading (Hilbert)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open Chain.Scale.Report.Gain.Carrier (sharpen)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (sharpen_decays)
open Reverse (normAt)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q z : Letters A} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {hz : ∀ S x, 0 < entries z S x} {ε C y : ℝ}
    {F G : Layers A} {f g : Word A s → ℝ}

open Scope (Panel pay)
open Meet (PositiveScale)
open Meet.Taylor (slow_const slow_add slow_pow)

variable {I : Type} {l : Filter I} {a : I → ℝ} {S R : I → ℕ}
    {i j b : ℕ}

open Actual.Whitney.Dual (gate)
open Potential.Change (partial_bound)

theorem payment (hy : PositiveScale l a) (hs : Panel l a S) (b i : ℕ) (C D : ℝ) :
    ∀ᶠ t in l, ((S t+1:ℕ):ℝ)*C*D*((1+(S t:ℝ))^b*a t)^(i+1) ≤ a t^i ∧
      C*(2*(3*((1+(S t:ℝ))^b*a t))^(i+1)) ≤ a t^i := by
  have ht := slow_pow hy (slow_add (slow_const hy 1) hs.slow) b
  have hp := ((slow_add hs.slow (slow_const hy 1)).mul (slow_const hy C)).mul
    (slow_const hy D)
  have hq := (slow_const hy (C*2)).mul
    (slow_pow hy ((slow_const hy 3).mul ht) (i+1))
  filter_upwards [pay hy (hp.mul (slow_pow hy ht (i+1))) (Nat.lt_succ_self i),
    pay hy hq (Nat.lt_succ_self i)] with t h₁ h₂
  constructor
  · rw [Nat.cast_add,Nat.cast_one,mul_pow _ (a t),← mul_assoc]
    exact h₁
  rw [← mul_assoc (3:ℝ),mul_pow,← mul_assoc,← mul_assoc]
  exact h₂

theorem tail_price (hy : PositiveScale l a) (hs : Panel l a S)
    (hδ : 0 < δ) (hC : 0 ≤ C) (i : ℕ) :
    ∀ᶠ t in l, C*exp (-(δ*S t)) ≤ a t^i := by
  filter_upwards [hs.decay hy hδ (i+1),pay hy (slow_const hy C) (Nat.lt_succ_self i)] with t ht hh
  exact (mul_le_mul_of_nonneg_left ht hC).trans hh

theorem gate_price (hy : PositiveScale l a) (hs : Panel l a S)
    {p q : I → Letters A} (hp : ∀ i L x, 0 < entries (p i) L x)
    (hq : ∀ i L x, 0 < entries (q i) L x)
    (hne : Bounds.Near l a p q) (hk : 2 ≤ k) (hδ : 0 < δ) (hC : 0 ≤ C) (D : ℝ) (i : ℕ) :
    ∀ᶠ t in l,
      (∀ F : Layers A, Decays (p t) (2*k) δ D F →
        normAt (q t) k (gate (p t) (q t) (S t) (partialWord F (S t)) -
          partialWord (sharpen (p t) (q t) F) (S t)) ≤ a t^i) ∧
      ∀ X : Word A (S t) → ℝ, (∀ x, |X x| ≤ C) →
        normAt (q t) k (gate (p t) (q t) (S t) X - X) ≤ a t^i := by
  have hi : 2 ≤ (i+1)*k := hk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos i))
  obtain ⟨b,hb⟩ := hne (2*((i+1)*k)) (by omega)
  obtain ⟨c,hc'⟩ := hne ((i+1)*k) hi
  filter_upwards [hb,hc',payment hy hs b i (4*3^((i+1)*k)) D,payment hy hs c i C 0]
    with t hb hc' h₁ h₂
  constructor
  · exact fun F hF => (partial_bound (hp t) (hq t) hδ hF (by omega)
      (Nat.succ_pos i) hb (S t)).trans h₁.1
  rw [Dual.distance_flip] at hc'
  exact fun _ hX => (Dual.lost (hq t) (by omega) (Nat.succ_pos i) hc' hC hX).trans h₂.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column
end
