module

public import ONModel3D.StatisticalMechanics.Cylinder.Expansion.Definition
import ONModel3D.StatisticalMechanics.Cylinder.Linear.Mirror
import Mathlib.Tactic

/-! Site reflections preserve the kernel on each cyclic axis, without
a parity restriction on the period. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion

open PhaseDiagram Stiffness.Slab
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step Prism transform transform_even cosineSymbol)
open Concentration (Axis timeAxis firstAxis secondAxis)

variable {N : ℕ+}

private theorem reflect {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T}
    {n : ℕ} {i : Fin 3} (A : Axis (step p) i n) (β h : ℝ) (j : Fin N) (x : T) :
    torusKernel 0 j β h p (Linear.reverse A x) = torusKernel 0 j β h p x := by
  rw [torusKernel, torusKernel, kernel_eq_fieldLaw, kernel_eq_fieldLaw]
  simpa only [map_zero, zero_add] using
    Face.integral_fieldLaw_affine p (Linear.reverse A) (Equiv.refl _) (Linear.preserves A) 0
      β (0 : Fin N) h (fun η => (η 0).val j * (η x).val j)

theorem transform_kernel (n : ℕ) [NeZero n] (L : ℕ+) (β h : ℝ) (j : Fin N)
    (k : Prism n L.val) :
    transform (torusKernel 0 j β h (prismMap n L.val)) k =
      cosineSymbol (torusKernel 0 j β h (prismMap n L.val)) k := by
  apply transform_even
  · intro x
    have he : Linear.reverse (timeAxis n L) x = (-x.1,x.2) := by
      change x - (x.1 + x.1,0) = _
      ext <;> simp
    rw [← he, reflect]
  · intro x
    have he : Linear.reverse (firstAxis n L) x = (x.1,-x.2.1,x.2.2) := by
      change x - (0,x.2.1 + x.2.1,0) = _
      ext <;> simp
    rw [← he, reflect]
  · intro x
    have he : Linear.reverse (secondAxis n L) x = (x.1,x.2.1,-x.2.2) := by
      change x - (0,0,x.2.2 + x.2.2) = _
      ext <;> simp
    rw [← he, reflect]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Expansion
