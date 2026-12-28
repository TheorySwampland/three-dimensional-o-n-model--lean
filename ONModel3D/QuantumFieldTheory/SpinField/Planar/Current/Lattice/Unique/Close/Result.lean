module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Close.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Close.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Close.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Extend

/-!
# A neutral vector of dimension two is zero

The normal component vanishes against all words in front of the plane, so by
analyticity against all exterior words. The exterior words span the radial
space. Exchanging coordinates gives the other two components. The input is a
symmetric approximation of the exponentials on sparse cubes.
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
open Stress.Insertion.Radial (spatial spatial_inner boundedOrbit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}
    {D : VectorKernel} {v : Fin 3 → Magnetic K Δ}

theorem first_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hap : Approximates (Window.regular hν hS h) h.reconstruction) (hD : Neutral K Δ D v) :
    v 0 = 0 := by
  refine zero_of_outside fun n l y hy ho => ?_
  refine Identify.read_all hν hS h l (F := fun _ => 0) (fun _ _ => analyticAt_const) (v 0)
    (fun u hu hp => ?_) y ⟨hy, ho⟩
  exact (hD.represents 0 n l u hu.1 hu.2).trans (front_zero hν hS h ht hap hD l hu.1 hp)

/-- A conserved vector of dimension two without charge has no radial vector. -/
theorem neutral_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist)
    (hap : Approximates (Window.regular hν hS h) h.reconstruction) (hD : Neutral K Δ D v) :
    v = 0 := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  funext j
  let τ := Equiv.swap (0 : Fin 3) j
  have hτ (i) : τ (τ i) = i := Equiv.swap_apply_self 0 j i
  have hz := first_zero hν hS h ht hap (turn_neutral hc hb hD hτ)
  rw [show τ 0 = j from Equiv.swap_apply_left 0 j] at hz
  have hi := spatial_inner hc (turnMatrix_orthogonal τ) (v j) (v j)
  rw [hz, inner_zero_left] at hi
  exact inner_self_eq_zero.mp hi.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
