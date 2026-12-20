module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Half
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ReflectionKernel

/-! Gaussian domination for the full vector-spin partition function on a
dyadic torus. The two halves carry the product surface measure on spins,
not independent measures on the coordinates of a spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open StatMech.FrontierA

namespace Periodic

variable {N : ℕ+} {k : ℕ} {β : ℝ}

variable {i : Fin 3}

theorem shiftedWeight_factor (β : ℝ) (h : Fields N k) (η ζ : HalfConfig N k i) :
    shiftedWeight β h (joinSpins N (halfEquiv k i) (η,ζ)) =
      halfWeight β (lower i h) η * halfWeight β (upper i h) ζ *
        Real.exp (β * ∑ q : BoundaryIndex N k,
          boundaryFeature (lower i h) q η * boundaryFeature (upper i h) q ζ) := by
  simp only [shiftedWeight,joined_component,isingTorus_shiftedWeight_factor_boundary,
    isingTorusUpperHalfWeight_eq_lowerHalfWeight,Finset.prod_mul_distrib]
  rw [← Real.exp_sum,← Finset.mul_sum,Fintype.sum_prod_type]
  rfl

theorem shiftedPartition_halves (β : ℝ) (i : Fin 3) (h : Fields N k) :
    shiftedPartition β h =
      ReflectionKernel.integral (spinProduct N (Half k i)) β
        (boundaryFeature (lower i h)) (boundaryFeature (upper i h))
        (halfWeight β (lower i h)) (halfWeight β (upper i h)) := by
  have hm := joinSpins_preserving N (halfEquiv k i)
  have hi := (continuous_shiftedWeight β h).integrable_of_hasCompactSupport
    (μ := spinProduct N (DyadicTorus k)) (.of_compactSpace _)
  rw [shiftedPartition,← hm.integral_comp' (shiftedWeight β h)]
  refine (integral_prod _ (hm.integrable_comp_of_integrable hi)).trans ?_
  simp only [Function.comp_apply,shiftedWeight_factor,ReflectionKernel.integral]

theorem lower_polarizeLower (i : Fin 3) (h : Fields N k) :
    lower i (fun j => isingTorusPolarizeLower i (h j)) = lower i h := by
  funext j x
  exact ite_eq_left x.property

theorem upper_polarizeLower (i : Fin 3) (h : Fields N k) :
    upper i (fun j => isingTorusPolarizeLower i (h j)) = lower i h := by
  funext j x
  have hn : ¬ isingTorusInLowerHalf i (isingTorusReflectSite i x.val) :=
    fun he => (isingTorusReflectSite_not_lower_iff i _).mp he x.property
  simp only [upper,lower,isingTorusPolarizeLower,ite_eq_right hn,
    isingTorusReflectSite_involutive]

theorem lower_polarizeUpper (i : Fin 3) (h : Fields N k) :
    lower i (fun j => isingTorusPolarizeUpper i (h j)) = upper i h := by
  funext j x
  exact ite_eq_left x.property

theorem upper_polarizeUpper (i : Fin 3) (h : Fields N k) :
    upper i (fun j => isingTorusPolarizeUpper i (h j)) = upper i h := by
  funext j x
  have hn : ¬ isingTorusInLowerHalf i (isingTorusReflectSite i x.val) :=
    fun he => (isingTorusReflectSite_not_lower_iff i _).mp he x.property
  exact ite_eq_right hn

theorem shiftedPartition_reflection (hβ : 0 ≤ β) (i : Fin 3) (h : Fields N k) :
    2 * shiftedPartition β h ≤
      shiftedPartition β (fun j => isingTorusPolarizeLower i (h j)) +
        shiftedPartition β (fun j => isingTorusPolarizeUpper i (h j)) := by
  simp only [shiftedPartition_halves β i,lower_polarizeLower,upper_polarizeLower,
    lower_polarizeUpper,upper_polarizeUpper]
  exact ReflectionKernel.polarization _ hβ _ _ _ _

/-- The shifted partition function is maximized at zero simultaneously
for every real field on every spin component. -/
theorem gaussian_domination (hβ : 0 ≤ β) (h : Fields N k) :
    shiftedPartition β h ≤ shiftedPartition β (0 : Fields N k) :=
  Dissemination.le_zero_shift
    (polarizes_of_unshifted (shiftedPartition_translate β) (shiftedPartition_reflection hβ))
    (shiftedPartition_const N k β) h

end Periodic

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
