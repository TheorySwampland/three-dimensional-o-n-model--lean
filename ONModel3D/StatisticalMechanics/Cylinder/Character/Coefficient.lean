module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Post
import Mathlib.Tactic

/-! Columnwise Haar integration and the trace formula with the
inverse character. The source need not yet be unitary. -/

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
variable {ι κ : Type}
  (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W) (A : Module.End ℂ W)

theorem column_integral (i : ι) (j : κ) :
    c.coord j (compressed hR hU A (column b i (c j)) (b i)) =
      ∫ g, b.coord i (R g⁻¹ (b i)) * c.coord j ((U g * A) (c j)) ∂haar G := by
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  have he := (LinearMap.toContinuousLinearMap (c.coord j)).integral_comp_comm
    (integrable_orbit hR hU (A.comp (column b i (c j))) (b i))
  refine he.symm.trans (integral_congr_ae (ae_of_all _ fun g => ?_))
  change c.coord j (orbit R U (A.comp (column b i (c j))) (b i) g) = _
  simp only [orbit, LinearMap.comp_apply, column_apply, map_smul, smul_eq_mul, mul_apply_eq_comp]

include hR hU in
omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_coefficient (i : ι) (j : κ) :
    Continuous fun g => b.coord i (R g⁻¹ (b i)) * c.coord j ((U g * A) (c j)) :=
  ((b.coord i).continuous_of_finiteDimensional.comp ((hR _).comp continuous_inv)).mul
    ((c.coord j).continuous_of_finiteDimensional.comp (hU _))

include hR hU in
theorem compressed_integral :
    LinearMap.trace ℂ _ (compressed hR hU A) =
      ∫ g, LinearMap.trace ℂ _ (R g⁻¹) * LinearMap.trace ℂ _ (U g * A) ∂haar G := by
  let bv := Module.finBasis ℂ V
  let cw := Module.finBasis ℂ W
  have hi := continuous_coefficient hR hU bv cw A
  rw [trace_hom bv cw]
  simp_rw [column_integral, trace_coords bv, trace_coords cw, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (continuous_finsetSum _ (fun j _ => hi i j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ =>
    (hi i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm

include hR hU in
theorem inverse_trace (hA : ∀ g, A * U g = U g * A) :
    (∫ g, LinearMap.trace ℂ _ (R g⁻¹) * LinearMap.trace ℂ _ (U g * A) ∂haar G) =
      LinearMap.trace ℂ _ (post R U A hA) :=
  (compressed_integral hR hU A).symm.trans (compressed_trace hR hU A hA)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
