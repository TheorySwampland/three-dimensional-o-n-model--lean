module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Identify

/-! Relative entropy of the true angles that remain hidden after a
mixed record. The newly read pattern excludes previously pinned sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics InformationTheory
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (klDiv_ratio)
open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ)

def contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) (e : Pattern 2 Q) :=
  Real.log (nextDensity ν X U (J ∪ P) D A p Q e / nextDensity ν X U J D A p Q e)

theorem continuous_contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) : Continuous (contrast ν X U J P Q D A p) :=
  ((nextDensity_continuous ν X U (J ∪ P) D A p Q).div (nextDensity_continuous ..)
    (fun _ => (nextDensity_pos ..).ne')).log
      (fun _ => (div_pos (nextDensity_pos ..) (nextDensity_pos ..)).ne')

theorem measurable_contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag) :
    Measurable (Function.uncurry (contrast ν X U J P Q D A)) := by
  have h (V) : Measurable (Function.uncurry (fun p => nextDensity ν X U V D A p Q)) :=
    ((measurable_density ..).comp (measurable_fill Q)).div
      ((measurable_density ..).comp measurable_fst)
  exact ((h (J ∪ P)).div (h J)).log

theorem contrast_on (J P Q : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {p q : Sample} (h₁ : ∀ i ∈ J ∪ P, p.1.1 i = q.1.1 i)
    (h₂ : ∀ j ∈ D, p.1.2 j = q.1.2 j) (h₃ : ∀ j ∈ A, p.2 j = q.2 j)
    (e : Pattern 2 Q) : contrast ν X U J P Q D A p e = contrast ν X U J P Q D A q e := by
  have h (V) (hv : V ⊆ J ∪ P) :
      nextDensity ν X U V D A p Q e = nextDensity ν X U V D A q Q e := by
    have he : ∀ i ∈ V ∪ Q, (fill Q (p,e)).1.1 i = (fill Q (q,e)).1.1 i := by
      intro i hi
      by_cases h : i ∈ Q
      · simp [fill,White.fill,fillRegion,h]
      simp [fill,White.fill,fillRegion,h,h₁ i (hv ((mem_union.mp hi).resolve_right h))]
    rw [nextDensity,nextDensity,density_on ν X _ hd ha _ _ he h₂ h₃,
      density_on ν X _ hd ha p q (fun i hi => h₁ i (hv hi)) h₂ h₃]
  rw [contrast,contrast,h _ (Subset.refl _),h J subset_union_left]

def priceOf (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :=
  ∫ e, contrast ν X U J P Q D A p e ∂Magnetic.reading ν X U (J ∪ P) D A p Q

variable (D : Finset White.Tag) (A : Finset Tag) (p : Sample)

private theorem sdiff_old (h : Q ⊆ U \ (J ∪ P)) : Q ⊆ U \ J :=
  h.trans (sdiff_subset_sdiff (Subset.refl U) subset_union_left)

theorem priceOf_nonneg (h : Q ⊆ U \ (J ∪ P)) :
    0 ≤ priceOf ν X U J P Q D A p := by
  let M := Magnetic.reading ν X U (J ∪ P) D A p Q
  let f := contrast ν X U J P Q D A p
  have hi : Integrable f M :=
    (continuous_contrast ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ e, Real.exp (-f e) ∂M) = Real.exp 0 := by
    rw [Real.exp_zero]
    refine Eq.trans ?_ (nextDensity_mass ν X U J D A p (sdiff_old h))
    unfold M
    rw [integral_reading_density ν X D A p h]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    dsimp only [f,contrast]
    rw [Real.exp_neg,Real.exp_log (div_pos (nextDensity_pos ..) (nextDensity_pos ..)),
      inv_div,mul_div_cancel₀ _ (nextDensity_pos ..).ne']
  have hk : Integrable (fun e => -f e) M := hi.neg
  have ht := Dual.jensen hk he
  rw [integral_neg] at ht
  exact neg_nonpos.mp ht

theorem priceOf_eq (h : Q ⊆ U \ (J ∪ P)) :
    klDiv (Magnetic.reading ν X U (J ∪ P) D A p Q) (Magnetic.reading ν X U J D A p Q) =
      ENNReal.ofReal (priceOf ν X U J P Q D A p) := by
  exact klDiv_ratio (nextDensity_continuous ..).measurable (nextDensity_continuous ..).measurable
    (fun _ => nextDensity_pos ..) (fun _ => nextDensity_pos ..) (reading_eq ν X D A p h)
    (reading_eq ν X D A p (sdiff_old h)) (MeasurePreserving.id _)
    ((continuous_contrast ν X U J P Q D A p).integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
