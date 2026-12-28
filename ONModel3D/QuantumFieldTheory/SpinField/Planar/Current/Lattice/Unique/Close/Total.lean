module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Neutral

/-!
# Words outside the unit ball determine a vector

The exterior states are positive multiples of the inverted point states.
They span a dense space, so a vector orthogonal to all of them is zero.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Positive (Magnetic outside)
open Stress.Multiple.Expansion (Mode)
open scoped Topology RealInnerProductSpace
open Stress.Insertion.Radial (inner_lift_ext lift lin_vector lin_combine combine vector_eq_state
  inv_radius inv_twice state)
open Stress.Geometry (radius_pos)

variable {K : Kernel 2} {Δ : ℝ} {v : Magnetic K Δ}

theorem zero_of_outside (h : ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
    (∀ k, 1 < radius (y k)) → ⟪v, outside K Δ l y⟫ = 0) : v = 0 := by
  have hv (a : Insertion.Radial.Word) :
      ⟪v, Insertion.Radial.vector (magneticExtension K) Δ a⟫ = 0 := by
    let y : Config 2 a.length := inversion ∘ a.point
    have hi : inversion ∘ y = a.point := funext fun k => inv_twice (a.point k)
    have hr (k) : 0 < radius (a.point k) := radius_pos (a.nonzero k)
    have hy : Function.Injective y := fun j k he => a.distinct (by
      have := congrArg inversion he
      simpa only [y, Function.comp_apply, inv_twice] using this)
    have ho (k) : 1 < radius (y k) := by
      change 1 < radius (inversion (a.point k))
      rw [inv_radius (a.nonzero k)]
      exact (one_lt_inv₀ (hr k)).mpr (a.inside k)
    have hh := h a.length a.label y hy ho
    rw [outside, hi, real_inner_smul_right] at hh
    rw [vector_eq_state]
    refine (mul_eq_zero.mp hh).resolve_left (Finset.prod_pos fun k _ => ?_).ne'
    rw [show inversion (y k) = a.point k from inv_twice _]
    exact Real.rpow_pos_of_pos (hr k) _
  refine inner_lift_ext fun p => ?_
  rw [inner_zero_left, ← lin_vector, lin_combine, combine, inner_sum]
  exact Finset.sum_eq_zero fun k _ => by rw [real_inner_smul_right, hv, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
