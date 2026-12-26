module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Orbit
import Mathlib.Tactic

/-! Normalized Haar averaging maps ordinary linear maps onto
intertwiners and fixes the intertwiners pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {R : Representation ℂ G V} {U : Representation ℂ G W}
variable [FiniteDimensional ℂ V]
variable (hR : ∀ x, Continuous (fun g => R g x)) (hU : ∀ y, Continuous (fun g => U g y))

def mean (F : V →ₗ[ℂ] W) : V →ₗ[ℂ] W where
  toFun x := ∫ g, orbit R U F x g ∂haar G
  map_add' x y := by
    have hi := integral_add (integrable_orbit hR hU F x) (integrable_orbit hR hU F y)
    simpa only [orbit, map_add] using hi
  map_smul' c x := by
    simp only [orbit, map_smul, integral_smul, RingHom.id_apply]

theorem mean_apply (F : V →ₗ[ℂ] W) (x : V) :
    mean hR hU F x = ∫ g, orbit R U F x g ∂haar G := rfl

theorem mean_intertwines (F : V →ₗ[ℂ] W) (u : G) (x : V) :
    mean hR hU F (R u x) = U u (mean hR hU F x) := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  rw [mean_apply, ← integral_mul_left_eq_self _ u, mean_apply]
  simp_rw [orbit_move]
  exact (LinearMap.toContinuousLinearMap (U u)).integral_comp_comm (integrable_orbit hR hU F x)

def average : (V →ₗ[ℂ] W) →ₗ[ℂ] IntertwiningMap R U where
  toFun F := (mean hR hU F).intertwiningMap_of_isIntertwiningMap R U (mean_intertwines hR hU F)
  map_add' F F' := by
    refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    change mean hR hU (F+F') x = mean hR hU F x + mean hR hU F' x
    have hi := integral_add (integrable_orbit hR hU F x) (integrable_orbit hR hU F' x)
    simpa only [mean_apply, orbit, LinearMap.add_apply, map_add] using hi
  map_smul' c F := by
    refine IntertwiningMap.ext (LinearMap.ext fun x => ?_)
    change mean hR hU (c • F) x = c • mean hR hU F x
    simp only [mean_apply, orbit, LinearMap.smul_apply, map_smul, integral_smul]

theorem average_apply (F : V →ₗ[ℂ] W) (x : V) :
    average hR hU F x = ∫ g, orbit R U F x g ∂haar G := rfl

theorem average_fixed (F : IntertwiningMap R U) : average hR hU F.toLinearMap = F := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have he (x : V) (g : G) : orbit R U F.toLinearMap x g = F x := by
    rw [orbit, F.toLinearMap_apply, F.isIntertwining, ← mul_apply_eq_comp,
      ← map_mul U, mul_inv_cancel, map_one U]
    rfl
  refine DFunLike.ext _ _ fun x => ?_
  simp only [average_apply, he, integral_const, probReal_univ, one_smul]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
