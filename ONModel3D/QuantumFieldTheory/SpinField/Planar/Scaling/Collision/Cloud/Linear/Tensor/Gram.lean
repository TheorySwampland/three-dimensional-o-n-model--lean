module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Terminal.Assign.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Zero

/-! At zero vertical coupling the reflected site pairing splits across
the two independent copies. The common spin unit splits by leg count. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Replica (tags)
open Replica.Free (physical_zero mirrorLegs mirrorLegs_append)
open Terminal (tags_append tags_cons)

theorem tags_legs (c b : Bool) (p : List Site) :
    tags c (legs b p) = if b = c then p else [] := by
  induction p with
  | nil => simp [legs, tags]
  | cons x p ih =>
    rw [show legs b (x :: p) = (b,x) :: legs b p from rfl, tags_cons, ih]
    split <;> rfl

theorem mirrorLegs_legs (i : Fin 3) (k : ℤ) (c : Bool) (p : List Site) :
    mirrorLegs i k (legs c p) = legs c (p.map (axisReflection i k)) := by
  simp only [mirrorLegs, legs, List.map_map]
  rfl

theorem gram_legs {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (z : UnitFn) (n : ℕ) (i : Fin 3) (k : ℤ) (p l q r a b c d : List Site) :
    Ring.gram ν z n i k (legs true p ++ legs false q) (legs true l ++ legs false r)
      (legs true a ++ legs false c) (legs true b ++ legs false d) =
      site ν z n (l.map (axisReflection i k) ++ a) (p.map (axisReflection i k) ++ b) *
      site ν z n (r.map (axisReflection i k) ++ c) (q.map (axisReflection i k) ++ d) := by
  rw [Ring.gram, physical_zero hν]
  simp [mirrorLegs_append, mirrorLegs_legs, tags_append, tags_legs]
  simp only [site, legs, List.length_append, List.length_map, pow_add]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
