module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Isotropy
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# An even representative for the signed inner endpoint

Reflecting both the spin configuration and an arbitrary spectator
leaves each finite free integral unchanged. Averaging two representatives
therefore preserves the full signed identity and its uniform bound.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory
open Construction

variable {A t s : ℕ} {Ω : Finset Site} {X : Observable} {C : ℝ}

theorem integral_mirror (hX : Measurable X) (hx : DependsOn X (Ω : Set Site)) :
    (∫ σ, X (mirror σ) ∂(Report.freeLaw Ω).toMeasure) =
      ∫ σ, X σ ∂(Report.freeLaw Ω).toMeasure := by
  let O := XY.spinConjugation
  let τ := exterior (N := 2) 0
  have hf (η : Pattern 2 Ω) :
      X (mirror (fillRegion Ω τ η)) = X (fillRegion Ω τ (rotatePattern O Ω η)) := by
    change X (rotateConfig O (fillRegion Ω τ η)) = _
    rw [← rotate_fill]
    apply hx
    intro x h
    simp only [fillRegion, dite_eq_left (show x ∈ Ω from h)]
  have hm : Measurable (fun σ => X (mirror σ)) := hX.comp mirror.measurable
  rw [Report.freeLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (continuous_fill _ _).measurable.aemeasurable hm.aestronglyMeasurable,
    integral_map (continuous_fill _ _).measurable.aemeasurable hX.aestronglyMeasurable,
    integral_patternLaw, integral_patternLaw]
  have he := rotate_expectation O betaChi Ω 0 (fun η => X (fillRegion Ω τ η))
  have h0 : O ∘ (0 : Site → SpinSpace 2) = 0 := by ext x; simp
  rw [h0] at he
  exact (congrArg (finiteExpectation betaChi Ω 0) (funext hf)).trans he.symm

theorem bounded_mirror (hX : IsBoundedObservable X) : IsBoundedObservable (X ∘ mirror) := by
  obtain ⟨M,hM⟩ := hX.2
  exact ⟨hX.1.comp mirror.measurable, M, fun σ => hM _⟩

theorem even_weight (hb : Report.InnerBound A s t C) (ha : 1 ≤ A) (ht : 0 < t)
    (hts : t ≤ s) (hc : 0 ≤ C) (hX : IsScalarProbe X) (hx : DependsOn X (box t : Set Site)) :
    ∃ F : Observable, IsBoundedObservable F ∧ DependsOn F (shell s : Set Site) ∧
      IsEven F ∧ (∀ σ, |F σ| ≤ C * prediction X t) ∧
      ∀ H, IsBoundedObservable H →
        DependsOn H (↑(box (4*A*s) \ box s) : Set Site) →
        (∫ σ, X σ * H σ ∂(freeCube (A*s)).toMeasure) =
          ∫ σ, F σ * H σ ∂(Report.freeLaw (annulus A s)).toMeasure := by
  obtain ⟨F,hF,hf,hbound,hread⟩ := hb.weight ha ht hts hc hX.bounded hx
  have hfm := bounded_mirror hF
  have hmean : IsBoundedObservable (reflectMean F) :=
    ⟨(hF.1.add hfm.1).div measurable_const, _, reflectMean_bound hbound⟩
  refine ⟨reflectMean F,hmean,reflectMean_support hf,reflectMean_even _,reflectMean_bound hbound,?_⟩
  intro H hH hh
  have hsmall := Nat.le_mul_of_pos_left s ha
  have hlarge : 2*s ≤ 4*A*s := Nat.mul_le_mul_right _ (by omega)
  have hw := hread _ (bounded_mirror hH) (mirror_support hh)
  have hl : DependsOn (fun σ => X σ * H σ) (box (4*A*s) : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·) (dependsOn_box_mono (by omega : t ≤ 4*A*s) hx e)
      ((hh.mono (Finset.coe_subset.mpr Finset.sdiff_subset)) e)
  have hp := integral_mirror (hX.bounded.mul hH).1 hl
  have ho : IsEven X := fun σ => hX.orthogonal XY.spinConjugation σ _ (fun _ => rfl)
  simp only [ho _] at hp
  have hvol : freeCube (A*s) = Report.freeLaw (box (4*A*s)) := by rw [mul_assoc]; rfl
  rw [hvol] at hw ⊢
  have hu : DependsOn (fun σ => F (mirror σ) * H σ) (annulus A s : Set Site) :=
    fun _ _ e => congrArg₂ (· * ·)
      (((mirror_support hf).mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff
        (Cut.box_subset hlarge) (Cut.box_subset (Nat.div_le_self _ _))))) e)
      ((hh.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
        (Cut.box_subset (Nat.div_le_self _ _))))) e)
  have he := integral_mirror (hfm.mul hH).1 hu
  simp only [Function.comp_apply, mirror_mirror] at he hw
  have h₁ := hread H hH hh
  rw [hvol] at h₁
  simp only [reflectMean, div_mul_eq_mul_div, add_mul, integral_div]
  have hI : Integrable (fun σ => F (mirror σ) * H σ) (Report.freeLaw (annulus A s)).toMeasure :=
    (hfm.mul hH).integrable _
  rw [integral_add ((hF.mul hH).integrable _) hI,
    ← he, ← hw, hp, ← h₁, add_self_div_two]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
