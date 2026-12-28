module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Haar
import Mathlib.MeasureTheory.Group.Integral

/-!
# Internal averaging of bounded cylinder observations

The full orthogonal Haar law acts on the original spin configurations.
Averaging a bounded Borel observation preserves its support, selects the
internal scalar part and commutes with the finite Gibbs specification.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open MeasureTheory Filter StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram

/-- Bounded Borel observations on finitely many lattice sites, with no symmetries imposed. -/
def IsCylinderProbe (X : Observable) : Prop :=
  IsBoundedObservable X ∧ ∃ r, DependsOn X (box r : Set Site)

/-- Average over the full internal orthogonal group. -/
def internalAverage (X : Observable) : Observable :=
  fun σ => ∫ g, X (rotateConfig (spinAction g) σ) ∂(uniformGroup 2).toMeasure

variable {X Y : Observable} {S : Set Site}

theorem IsScalarProbe.cylinder (hX : IsScalarProbe X) : IsCylinderProbe X :=
  ⟨hX.bounded, hX.supported⟩

theorem IsBoundedObservable.internalAverage (hX : IsBoundedObservable X) :
    IsBoundedObservable (Fixed.internalAverage X) := by
  obtain ⟨C, hC⟩ := hX.2
  have hm := hX.1.comp (continuous_group_config 2).measurable
  refine ⟨(hm.stronglyMeasurable.integral_prod_left' (μ := (uniformGroup 2).toMeasure)).measurable,
    C, fun σ => ?_⟩
  simpa only [Fixed.internalAverage, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const
      (f := fun g : SpinGroup 2 => X (rotateConfig (spinAction g) σ))
      (μ := (uniformGroup 2).toMeasure) (C := C)
      (Eventually.of_forall fun g => (Real.norm_eq_abs _).le.trans (hC _))

theorem internalAverage_dependsOn (hx : DependsOn X S) : DependsOn (internalAverage X) S := by
  intro σ τ h
  apply integral_congr_ae
  filter_upwards with g
  apply hx
  intro i hi
  change rotatePoint (spinAction g) (σ i) = rotatePoint (spinAction g) (τ i)
  rw [h i hi]

theorem internalAverage_rotate (X : Observable) (O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2)
    (σ : SpinConfiguration 2) :
    internalAverage X (rotateConfig O σ) = internalAverage X σ := by
  let u : SpinGroup 2 := (Unitary.linearIsometryEquiv.symm O)⁻¹
  have he (g : SpinGroup 2) :
      rotateConfig (spinAction (u * g)) σ =
        rotateConfig (spinAction g) (rotateConfig O σ) := by
    funext i
    apply Subtype.ext
    change spinAction (u * g) (σ i).val = spinAction g (O (σ i).val)
    rw [spinAction, mul_inv_rev, map_mul,
      show Unitary.linearIsometryEquiv u⁻¹ = O by simp [u]]
    rfl
  have hi := integral_mul_left_eq_self (μ := (uniformGroup 2).toMeasure)
    (fun g => X (rotateConfig (spinAction g) σ)) u
  simp only [he] at hi
  exact hi

theorem IsCylinderProbe.internalAverage (hX : IsCylinderProbe X) :
    IsScalarProbe (Fixed.internalAverage X) := by
  obtain ⟨r, hr⟩ := hX.2
  refine ⟨hX.1.internalAverage, ⟨r, internalAverage_dependsOn hr⟩, ?_⟩
  intro O σ τ h
  rw [show τ = rotateConfig O σ from funext fun i => Subtype.ext (h i), internalAverage_rotate]

theorem IsScalarProbe.internalAverage_eq (hX : IsScalarProbe X) : internalAverage X = X := by
  funext σ
  have he (g : SpinGroup 2) : X (rotateConfig (spinAction g) σ) = X σ :=
    hX.orthogonal _ _ _ fun _ => rfl
  simp [internalAverage, he]

theorem internalAverage_reindex (X : Observable) (τ : Site → Site) :
    internalAverage (fun σ => X (σ ∘ τ)) = fun σ => internalAverage X (σ ∘ τ) :=
  rfl

private theorem integrable_internal_action (hX : IsBoundedObservable X)
    (σ : SpinConfiguration 2) :
    Integrable (fun g : SpinGroup 2 => X (rotateConfig (spinAction g) σ))
      (uniformGroup 2).toMeasure := by
  obtain ⟨C, hC⟩ := hX.2
  have hm := hX.1.comp ((continuous_group_config 2).comp
    (continuous_id.prodMk (continuous_const (y := σ)))).measurable
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _))

theorem internalAverage_linear (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (a b : ℝ) :
    internalAverage (a • X + b • Y) = a • internalAverage X + b • internalAverage Y := by
  funext σ
  simp only [internalAverage, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add ((integrable_internal_action hX σ).const_mul a)
    ((integrable_internal_action hY σ).const_mul b), integral_const_mul, integral_const_mul]

theorem internalAverage_mul (hX : IsScalarProbe X) (Y : Observable) :
    internalAverage (fun σ => X σ * Y σ) = fun σ => X σ * internalAverage Y σ := by
  funext σ
  have he (g : SpinGroup 2) : X (rotateConfig (spinAction g) σ) = X σ :=
    hX.orthogonal _ _ _ fun _ => rfl
  simp only [internalAverage, he, integral_const_mul]

theorem integral_internalAverage (hX : IsBoundedObservable X)
    (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    (∫ σ, internalAverage X σ ∂μ.toMeasure) =
      ∫ g, ∫ σ, X (rotateConfig (spinAction g) σ) ∂μ.toMeasure ∂(uniformGroup 2).toMeasure := by
  obtain ⟨C, hC⟩ := hX.2
  have hm := hX.1.comp (continuous_group_config 2).measurable
  symm
  exact integral_integral_swap (f := fun g σ => X (rotateConfig (spinAction g) σ))
    (Integrable.of_bound hm.aestronglyMeasurable C
      (.of_forall fun _ => (Real.norm_eq_abs _).le.trans (hC _)))

theorem internalAverage_gibbsAverage (hX : IsBoundedObservable X) (Λ : Finset Site) :
    internalAverage (gibbsAverage Λ X) = gibbsAverage Λ (internalAverage X) := by
  funext σ
  change _ = ∫ τ, internalAverage X τ ∂(updateLaw betaChi Λ σ).toMeasure
  rw [integral_internalAverage hX]
  apply integral_congr_ae
  filter_upwards with g
  let O := spinAction g
  change gibbsAverage Λ X (rotateConfig O σ) =
    gibbsAverage Λ (X ∘ rotateConfig O) σ
  rw [gibbsAverage_finite hX.1, gibbsAverage_finite (hX.1.comp (rotateConfig O).measurable)]
  change finiteExpectation betaChi Λ (O ∘ (fun x => (σ x).val))
    (fun η => X (fillRegion Λ (rotateConfig O σ) η)) = _
  rw [rotate_expectation]
  simp only [rotate_fill, Function.comp_apply]

theorem IsCylinderProbe.gibbsAverage (hX : IsCylinderProbe X) (Λ : Finset Site) :
    IsCylinderProbe (Fixed.gibbsAverage Λ X) := by
  obtain ⟨r, hr⟩ := hX.2
  obtain ⟨R, hR⟩ := (eventually_subset_box ((box r ∪ neighborhood Λ) \ Λ)).exists
  exact ⟨hX.1.gibbsAverage Λ, R,
    (gibbsAverage_dependsOn hX.1.1 hr Λ).mono (Finset.coe_subset.mpr hR)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
