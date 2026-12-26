module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Frame
import Mathlib.Tactic

/-! The conjugation action on linear maps is continuous
pointwise. All the orbit integrals below are vector-valued
integrals in the finite-dimensional target space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {R : Representation ℂ G V} {U : Representation ℂ G W}

theorem continuous_variable (hU : ∀ y, Continuous (fun g => U g y)) {v : G → W}
    (hv : Continuous v) : Continuous fun g => U g (v g) := by
  let b := Module.finBasis ℂ W
  have he : (fun g => U g (v g)) = fun g => ∑ i, b.coord i (v g) • U g (b i) := by
    funext g
    have hx := congrArg (U g) (b.sum_repr (v g))
    rw [map_sum] at hx
    simp only [map_smul] at hx
    exact hx.symm
  rw [he]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp hv).smul (hU _)

def orbit (R : Representation ℂ G V) (U : Representation ℂ G W) (F : V →ₗ[ℂ] W)
    (x : V) (g : G) : W :=
  U g (F (R g⁻¹ x))

omit [TopologicalSpace G] [FiniteDimensional ℂ W] in
theorem orbit_move (R : Representation ℂ G V) (U : Representation ℂ G W)
    (F : V →ₗ[ℂ] W) (x : V) (u g : G) :
    orbit R U F (R u x) (u*g) = U u (orbit R U F x g) := by
  have h : R (u*g)⁻¹ (R u x) = R g⁻¹ x := by
    rw [← mul_apply_eq_comp, ← map_mul R, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [orbit, h, orbit, map_mul U, mul_apply_eq_comp]

variable [IsTopologicalGroup G] [FiniteDimensional ℂ V]
variable (hR : ∀ x, Continuous (fun g => R g x)) (hU : ∀ y, Continuous (fun g => U g y))
include hR hU

theorem continuous_orbit (F : V →ₗ[ℂ] W) (x : V) : Continuous (orbit R U F x) :=
  continuous_variable hU (F.continuous_of_finiteDimensional.comp ((hR x).comp continuous_inv))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem integrable_orbit (F : V →ₗ[ℂ] W) (x : V) : Integrable (orbit R U F x) (haar G) :=
  (continuous_orbit hR hU F x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
