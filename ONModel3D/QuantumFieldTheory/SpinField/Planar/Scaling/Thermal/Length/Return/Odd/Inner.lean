module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Cauchy

/-! Reflection positivity on the active row for an arbitrary
signed finite combination of inner readings against a single
fixed exterior. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Collision.Replica Collision.Replica.Reflect
open Collision.Replica.Free (Dose Legs)
open Collision.Ring (innerTest innerTest_local outerTest outerTest_local form_scaled
  form_exterior scaled gram exterior side inside)

variable {ν : State} {J : Type} {i : Fin 3} {k : ℤ} {above : Bool}

private theorem sum_local (z : UnitFn) (n : ℕ) (a : Finset J) (c : J → ℝ) (U V : J → Legs)
    (hi : ∀ j ∈ a, inside (side i k (!above)) (U j) (V j)) :
    Local (side i k above) (fun w => ∑ j ∈ a, c j • innerTest z n i k (U j) (V j) w) :=
  Local.sum a _ fun j hj => (innerTest_local z n (hi j hj)).smul (c j)

theorem inner_cauchy (hν : Active ν) (z : UnitFn) (n : ℕ)
    {i : Fin 3} {k : ℤ} {above : Bool} {K J : Type} {f : K → Dose} {s : Finset K}
    {P N : Legs} (he : inside (side i k above) P N)
    (hf : ((Layer.total f s).support : Set Site) ⊆ side i k above)
    (a : Finset J) (c : J → ℝ) (U V : J → Legs)
    (hi : ∀ j ∈ a, inside (side i k (!above)) (U j) (V j)) :
    (∑ j ∈ a, c j * scaled ν z n f s (U j ++ P) (V j ++ N)) ^ 2 ≤
      (∑ j ∈ a, ∑ l ∈ a, c j * c l * gram ν z n i k (U j) (V j) (U l) (V l)) *
        exterior ν z n i k f s P N := by
  let H (j : J) := innerTest z n i k (U j) (V j)
  let X := fun w => ∑ j ∈ a, c j • H j w
  let Y := outerTest ν z n f s P N
  have hx : Local (side i k above) X := sum_local z n a c U V hi
  have hy : Local (side i k above) Y := outerTest_local ν z n he hf
  have hs : form ν i k X Y =
      ∑ j ∈ a, c j * scaled ν z n f s (U j ++ P) (V j ++ N) := by
    have hc (j) (hj : j ∈ a) := ((innerTest_local z n (hi j hj)).smul (c j)).continuous
    unfold X H
    rw [form_sum_left ν i k a _ hc hy.continuous]
    simp only [Y, form_smul_left, form_scaled]
  rw [← hs, ← hν.form_gram_sum z n i k a c U V, ← form_exterior]
  cases above
  · exact hν.cauchy_below hx hy
  · exact hν.cauchy hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
