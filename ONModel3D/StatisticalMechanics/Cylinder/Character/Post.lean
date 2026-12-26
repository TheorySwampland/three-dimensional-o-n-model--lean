module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Average
import Mathlib.Tactic

/-! Trace of the endomorphism induced by postcomposition. Cycling
the two maps across the trace reduces it to a trace on all
linear maps, with one Haar average inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

section Algebra

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (R : Representation ℂ G V) (U : Representation ℂ G W)

def forget : IntertwiningMap R U →ₗ[ℂ] V →ₗ[ℂ] W where
  toFun f := f.toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finite [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    Module.Finite ℂ (IntertwiningMap R U) :=
  Module.Finite.of_injective (forget R U) (IntertwiningMap.toLinearMap_injective R U)

def post (A : Module.End ℂ W) (hA : ∀ g, A * U g = U g * A) :
    Module.End ℂ (IntertwiningMap R U) :=
  IntertwiningMap.llcomp R U U ⟨A,hA⟩

theorem post_apply (A : Module.End ℂ W) (hA : ∀ g, A * U g = U g * A)
    (F : IntertwiningMap R U) (x : V) : post R U A hA F x = A (F x) := rfl

def after (A : Module.End ℂ W) : Module.End ℂ (V →ₗ[ℂ] W) where
  toFun F := A.comp F
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

end Algebra

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {R : Representation ℂ G V} {U : Representation ℂ G W}
variable [FiniteDimensional ℂ V]
variable (hR : ∀ x, Continuous (fun g => R g x)) (hU : ∀ y, Continuous (fun g => U g y))

def compressed (A : Module.End ℂ W) : Module.End ℂ (V →ₗ[ℂ] W) :=
  (forget R U).comp ((average hR hU).comp (after A))

theorem compressed_apply (A : Module.End ℂ W) (F : V →ₗ[ℂ] W) (x : V) :
    compressed hR hU A F x = ∫ g, orbit R U (A.comp F) x g ∂haar G := rfl

theorem compressed_trace (A : Module.End ℂ W) (hA : ∀ g, A * U g = U g * A) :
    LinearMap.trace ℂ _ (compressed hR hU A) = LinearMap.trace ℂ _ (post R U A hA) := by
  have := finite R U
  rw [compressed, LinearMap.trace_comp_comm']
  exact congrArg (LinearMap.trace ℂ _) (LinearMap.ext fun F => average_fixed hR hU (post R U A hA F))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
