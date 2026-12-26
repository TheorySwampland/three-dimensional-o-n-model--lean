module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Cauchy.Inner
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Twin.Basic

/-! A signed finite linear combination of inner words against a fixed
tilted exterior. Each separate vacuum denominator occurs exactly twice
in the exterior square. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open NonGaussian Replica Reflect
open Free (Dose Legs)

variable {ν : State} {K J : Type} {i : Fin 3} {k : ℤ} {above : Bool}
  {f : K → Dose} {s : Finset K} {P N : Legs}

theorem form_exterior (ν : State) (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ)
    (f : K → Dose) (s : Finset K) (P N : Legs) :
    form ν i k (outerTest ν z n f s P N) (outerTest ν z n f s P N) =
      exterior ν z n i k f s P N := by
  unfold outerTest
  rw [form_smul_left, form_smul_right, Free.form_test, exterior, Layer.outerMass,
    Layer.twin_total, two_mul, pow_add _ (P.length + N.length)]
  ring

private theorem sum_local (z : UnitFn) (n : ℕ) (a : Finset J) (c : J → ℝ) (U V : J → Legs)
    (hi : ∀ j ∈ a, inside (side i k (!above)) (U j) (V j)) :
    Local (side i k above) (fun w => ∑ j ∈ a, c j • innerTest z n i k (U j) (V j) w) :=
  Local.sum a _ fun j hj => (innerTest_local z n (hi j hj)).smul (c j)

theorem gram_sum_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (a : Finset J) (c : J → ℝ) (U V : J → Legs)
    (hi : ∀ j ∈ a, inside (side i k (!above)) (U j) (V j)) :
    0 ≤ ∑ j ∈ a, ∑ l ∈ a, c j * c l * gram ν z n i k (U j) (V j) (U l) (V l) := by
  have hl := sum_local z n a c U V hi
  rw [← form_gram_sum hν z n i k a c U V]
  cases above
  · exact form_nonneg_below hν hl
  · exact form_nonneg hν hl

theorem exterior_nonneg (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (he : inside (side i k above) P N)
    (hf : ((Layer.total f s).support : Set Site) ⊆ side i k above) :
    0 ≤ exterior ν z n i k f s P N := by
  have hl := outerTest_local ν z n he hf
  rw [← form_exterior]
  cases above
  · exact form_nonneg_below hν hl
  · exact form_nonneg hν hl

/-- The exterior dose and fixed legs are on one side. Each inner word
is physically on the opposite side. Coefficients can have either sign. -/
theorem cauchy (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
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
  rw [← hs, ← form_gram_sum hν z n i k a c U V, ← form_exterior]
  cases above
  · exact Reflect.cauchy_below hν hx hy
  · exact Reflect.cauchy hν hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
