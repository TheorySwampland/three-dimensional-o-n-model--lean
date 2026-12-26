module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Derivative
import Mathlib.MeasureTheory.Function.Jacobian

/-! Area formula for injective maps with a finite measurable partition into
pieces with specified derivatives. In particular, tied coordinates can be assigned
to either side of a minimum or maximum on a whole piece. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport

open MeasureTheory Set
open scoped Function

variable {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)}
  {T : (ι → ℝ) → ι → ℝ} {J : (ι → ℝ) → ℝ}
local notation "E" => (ι → ℝ)

/-- The area formula for a given Jacobian on a measurable subset. -/
structure Area (S : Set E) (T : E → E) (J : E → ℝ) : Prop where
  image : MeasurableSet (T '' S)
  change : ∀ f : E → ℝ, IntegrableOn f (T '' S) →
    IntegrableOn (fun x => |J x| * f (T x)) S ∧
    (∫ x in S, |J x| * f (T x)) = ∫ y in T '' S, f y

theorem area_of_deriv [DecidableEq ι] (hS : MeasurableSet S) (hT : InjOn T S)
    {D : E → Matrix ι ι ℝ}
    (hD : ∀ x ∈ S, HasFDerivWithinAt T (linear (D x)) S x) :
    Area S T (fun x => (D x).det) := by
  refine ⟨measurable_image_of_fderivWithin hS hD hT, fun f hf => ?_⟩
  constructor
  · simpa only [det_linear, smul_eq_mul] using
      (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS hD hT f).mp hf
  · simpa only [det_linear, smul_eq_mul] using
      (integral_image_eq_integral_abs_det_fderiv_smul volume hS hD hT f).symm

theorem area_of_partition {κ : Type*} [Fintype κ] {U : κ → Set E}
    (hT : InjOn T S) (hS : S = ⋃ i, U i) (hm : ∀ i, MeasurableSet (U i))
    (hd : Pairwise (Disjoint on U)) (hU : ∀ i, Area (U i) T J) : Area S T J := by
  have hd' : Pairwise (Disjoint on fun i => T '' U i) := by
    intro i j hij
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    have he := hT (show y ∈ S by rw [hS]; exact mem_iUnion.mpr ⟨j, hy⟩)
      (show x ∈ S by rw [hS]; exact mem_iUnion.mpr ⟨i, hx⟩) e
    exact disjoint_left.mp (hd hij) hx (he ▸ hy)
  rw [hS]
  constructor
  · rw [image_iUnion]
    exact MeasurableSet.iUnion fun i => (hU i).image
  · intro f hf
    rw [image_iUnion] at hf ⊢
    have hfi := integrableOn_finite_iUnion.mp hf
    have hi := fun i => ((hU i).change f (hfi i)).1
    refine ⟨integrableOn_finite_iUnion.mpr hi, ?_⟩
    rw [integral_iUnion_fintype hm hd hi, integral_iUnion_fintype
      (fun i => (hU i).image) hd' hfi]
    exact Finset.sum_congr rfl fun i _ => ((hU i).change f (hfi i)).2

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport
