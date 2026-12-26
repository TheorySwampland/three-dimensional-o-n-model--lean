module

public import ONModel3D.StatisticalMechanics.Cylinder.Fock.Definition
import Mathlib.Tactic

/-! The branching space is exactly the space of intertwiners into the oscillator representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock

open Finset MeasureTheory Filter Restriction Rotor
open scoped Topology Matrix

variable {N d : ℕ+} {a : Occupation} {g : H N}

open Representation

def intertwine (R : Action N d) (a : Occupation) (f : branchingSpace R a) :
    IntertwiningMap (restrict R) (V N a) :=
  (f.val.codRestrict (polarization N a) (mem_branching.mp f.property).1
    ).intertwiningMap_of_isIntertwiningMap _ _ fun g x =>
      Subtype.ext ((mem_branching.mp f.property).2 g x)

def includeMap (R : Action N d) (a : Occupation) (f : IntertwiningMap (restrict R) (V N a)) :
    branchingSpace R a :=
  ⟨(polarization N a).subtype.comp f.toLinearMap,
    mem_branching.mpr ⟨fun x => (f x).property,
      fun g x => congrArg Subtype.val (IntertwiningMap.isIntertwining _ _ f g x)⟩⟩

def branchingEquiv (R : Action N d) (a : Occupation) :
    branchingSpace R a ≃ₗ[ℂ] IntertwiningMap (restrict R) (V N a) where
  toFun := intertwine R a
  invFun := includeMap R a
  left_inv _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  map_add' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := IntertwiningMap.ext (LinearMap.ext fun _ => rfl)

theorem multiplicity_eq (R : Action N d) (a : Occupation) :
    multiplicity R a = Module.finrank ℂ (IntertwiningMap (restrict R) (V N a)) :=
  (branchingEquiv R a).finrank_eq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Fock
end
