module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Held
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Covariance

/-! Reflection in the middle of the slab exchanges the two half-spaces
and conjugates reflection at height k to reflection at height 2m-k.
The resulting Gram identity extends to arbitrary finite real vectors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Replica.Free (Legs mirrorLegs mirrorLegs_append mirrorDose_zero physical_mirror)
open Cloud (Vector Term inner held)
open Collision.Ring (side gram)

private theorem held_legs (m : ℤ) {k : ℤ} {P : Legs}
    (hp : ∀ x ∈ P, x.2 ∈ side 0 k false) :
    ∀ x ∈ mirrorLegs 0 m P, x.2 ∈ side 0 (2*m-k) true := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hh : 2 * y.2 0 ≤ k := hp y hy
  change 2*m-k ≤ 2 * axisReflection 0 m y.2 0
  rw [axisReflection, Function.update_self]
  omega

theorem held_reflect (n : ℕ) {k : ℤ} {V : Vector} (hV : held (side 0 k false) V) :
    held (side 0 (2 * middle n - k) true) (reflect n V) := by
  refine Cloud.held_act fun u hu => ?_
  exact Cloud.held_basis ⟨held_legs _ (hV u hu).1, held_legs _ (hV u hu).2⟩

private theorem conjugate_axis (m k : ℤ) (x : Site) :
    axisReflection 0 (2*m-k) (axisReflection 0 m x) =
      axisReflection 0 m (axisReflection 0 k x) := by
  funext i
  by_cases hi : i = 0 <;> simp [axisReflection, hi]
  ring

private theorem conjugate_legs (m k : ℤ) (P : Legs) :
    mirrorLegs 0 (2*m-k) (mirrorLegs 0 m P) = mirrorLegs 0 m (mirrorLegs 0 k P) := by
  simp only [mirrorLegs, List.map_map, Function.comp_def, conjugate_axis]

private theorem length_legs (m : ℤ) (P : Legs) : (mirrorLegs 0 m P).length = P.length :=
  List.length_map _

variable {ν : State}

private theorem gram_reflect (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    (k : ℤ) (u v : Term) :
    gram ν z n 0 (2 * middle n - k) (imageTerm n u).1 (imageTerm n u).2
        (imageTerm n v).1 (imageTerm n v).2 =
      gram ν z n 0 k u.1 u.2 v.1 v.2 := by
  have hp := physical_mirror hν 0 (middle n) 0
    (mirrorLegs 0 k u.2 ++ v.1) (mirrorLegs 0 k u.1 ++ v.2)
  rw [mirrorDose_zero, mirrorLegs_append, mirrorLegs_append] at hp
  simp only [gram, imageTerm, length_legs, conjugate_legs, hp]

theorem inner_reflect (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ) (k : ℤ)
    (U V : Vector) :
    inner ν z n 0 (2 * middle n - k) (reflect n U) (reflect n V) =
      inner ν z n 0 k U V := by
  simp only [Cloud.inner, reflect, Cloud.sum_act, Cloud.sum_pure, gram_reflect hν]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
