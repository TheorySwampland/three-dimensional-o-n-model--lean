module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Truth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Relative entropy of the true angles that remain hidden after a
mixed record, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics InformationTheory
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision (klDiv_ratio)
open LayerBridge.Exterior (read continuous_read)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (ν : Channel.State) (X : ℝ)

variable (β) in
def contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) (e : Pattern 2 Q) :=
  Real.log (Budget.Trial.Magnetic.nextDensity β ν X U (J ∪ P) D A p Q e / Budget.Trial.Magnetic.nextDensity β ν X U J D A p Q e)

theorem continuous_contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag)
    (p : Sample) : Continuous (contrast β ν X U J P Q D A p) :=
  ((Budget.Trial.Magnetic.nextDensity_continuous ν X U (J ∪ P) D A p Q).div (Budget.Trial.Magnetic.nextDensity_continuous ..)
    (fun _ => (Budget.Trial.Magnetic.nextDensity_pos ..).ne')).log
      (fun _ => (div_pos (Budget.Trial.Magnetic.nextDensity_pos ..) (Budget.Trial.Magnetic.nextDensity_pos ..)).ne')

theorem measurable_contrast (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag) :
    Measurable (Function.uncurry (contrast β ν X U J P Q D A)) := by
  have h (V) : Measurable (Function.uncurry (fun p => Budget.Trial.Magnetic.nextDensity β ν X U V D A p Q)) :=
    ((Budget.Trial.Magnetic.measurable_density ..).comp (measurable_fill Q)).div
      ((Budget.Trial.Magnetic.measurable_density ..).comp measurable_fst)
  exact ((h (J ∪ P)).div (h J)).log

theorem contrast_on (J P Q : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    {p q : Sample} (h₁ : ∀ i ∈ J ∪ P, p.1.1 i = q.1.1 i)
    (h₂ : ∀ j ∈ D, p.1.2 j = q.1.2 j) (h₃ : ∀ j ∈ A, p.2 j = q.2 j)
    (e : Pattern 2 Q) : contrast β ν X U J P Q D A p e = contrast β ν X U J P Q D A q e := by
  have h (V) (hv : V ⊆ J ∪ P) :
      Budget.Trial.Magnetic.nextDensity β ν X U V D A p Q e = Budget.Trial.Magnetic.nextDensity β ν X U V D A q Q e := by
    have he : ∀ i ∈ V ∪ Q, (fill Q (p,e)).1.1 i = (fill Q (q,e)).1.1 i := by
      intro i hi
      by_cases h : i ∈ Q
      · simp [fill,White.fill,fillRegion,h]
      simp [fill,White.fill,fillRegion,h,h₁ i (hv ((mem_union.mp hi).resolve_right h))]
    rw [Budget.Trial.Magnetic.nextDensity,Budget.Trial.Magnetic.nextDensity,Budget.Trial.Magnetic.density_on ν X _ hd ha _ _ he h₂ h₃,
      Budget.Trial.Magnetic.density_on ν X _ hd ha p q (fun i hi => h₁ i (hv hi)) h₂ h₃]
  rw [contrast,contrast,h _ (Subset.refl _),h J subset_union_left]

variable (β) in
def priceOf (U J P Q : Finset Site) (D : Finset White.Tag) (A : Finset Tag) (p : Sample) :=
  ∫ e, contrast β ν X U J P Q D A p e ∂Budget.Trial.Magnetic.reading β ν X U (J ∪ P) D A p Q

variable (D : Finset White.Tag) (A : Finset Tag) (p : Sample)

private theorem sdiff_old (h : Q ⊆ U \ (J ∪ P)) : Q ⊆ U \ J :=
  h.trans (sdiff_subset_sdiff (Subset.refl U) subset_union_left)

theorem priceOf_nonneg (h : Q ⊆ U \ (J ∪ P)) :
    0 ≤ priceOf β ν X U J P Q D A p := by
  let M := Budget.Trial.Magnetic.reading β ν X U (J ∪ P) D A p Q
  let f := contrast β ν X U J P Q D A p
  have hi : Integrable f M :=
    (continuous_contrast ..).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ e, Real.exp (-f e) ∂M) = Real.exp 0 := by
    rw [Real.exp_zero]
    refine Eq.trans ?_ (Budget.Trial.Magnetic.nextDensity_mass (β := β) ν X U J D A p (sdiff_old h))
    unfold M
    rw [Budget.Trial.Magnetic.integral_reading_density ν X D A p h]
    refine integral_congr_ae (ae_of_all _ fun e => ?_)
    dsimp only [f,contrast]
    rw [Real.exp_neg,Real.exp_log (div_pos (Budget.Trial.Magnetic.nextDensity_pos ..) (Budget.Trial.Magnetic.nextDensity_pos ..)),
      inv_div,mul_div_cancel₀ _ (Budget.Trial.Magnetic.nextDensity_pos ..).ne']
  have hk : Integrable (fun e => -f e) M := hi.neg
  have ht := Dual.jensen hk he
  rw [integral_neg] at ht
  exact neg_nonpos.mp ht

theorem priceOf_eq (h : Q ⊆ U \ (J ∪ P)) :
    klDiv (Budget.Trial.Magnetic.reading β ν X U (J ∪ P) D A p Q) (Budget.Trial.Magnetic.reading β ν X U J D A p Q) =
      ENNReal.ofReal (priceOf β ν X U J P Q D A p) := by
  exact Stress.Fixed.Construction.Posterior.Precision.klDiv_ratio (Budget.Trial.Magnetic.nextDensity_continuous ..).measurable (Budget.Trial.Magnetic.nextDensity_continuous ..).measurable
    (fun _ => Budget.Trial.Magnetic.nextDensity_pos ..) (fun _ => Budget.Trial.Magnetic.nextDensity_pos ..) (Budget.Trial.Magnetic.reading_eq ν X D A p h)
    (Budget.Trial.Magnetic.reading_eq ν X D A p (sdiff_old h)) (MeasurePreserving.id _)
    ((continuous_contrast ν X U J P Q D A p).integrable_of_hasCompactSupport (.of_compactSpace _))

end

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics InformationTheory UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)

open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ)

theorem measurable_priceOf (ν : Channel.State) (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    (h : Q ⊆ U \ (J ∪ P)) : Measurable (priceOf β ν X U J P Q D A) := by
  have hm : Measurable (Function.uncurry (fun p => Budget.Trial.Magnetic.nextDensity β ν X U (J ∪ P) D A p Q)) :=
    ((Budget.Trial.Magnetic.measurable_density ..).comp (measurable_fill Q)).div
      ((Budget.Trial.Magnetic.measurable_density ..).comp measurable_fst)
  unfold priceOf
  simp_rw [Budget.Trial.Magnetic.integral_reading_density ν X D A _ h]
  exact ((hm.mul (measurable_contrast ..)).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 Q)).measurable

theorem next_on (ν : Channel.State) (X : ℝ) (J Q : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (e : Pattern 2 Q) :
    On J D A (fun p => Budget.Trial.Magnetic.nextDensity β ν X U J D A p Q e) := by
  intro p q h₁ h₂ h₃
  have he : ∀ i ∈ J ∪ Q, (fill Q (p,e)).1.1 i = (fill Q (q,e)).1.1 i := by
    intro i hi
    by_cases h : i ∈ Q
    · simp [fill,White.fill,fillRegion,h]
    simp [fill,White.fill,fillRegion,h,h₁ i ((mem_union.mp hi).resolve_right h)]
  change Budget.Trial.Magnetic.nextDensity β ν X U J D A p Q e = Budget.Trial.Magnetic.nextDensity β ν X U J D A q Q e
  rw [Budget.Trial.Magnetic.nextDensity,Budget.Trial.Magnetic.nextDensity,Budget.Trial.Magnetic.density_on ν X _ hd ha _ _ he h₂ h₃,
    Budget.Trial.Magnetic.density_on ν X _ hd ha p q h₁ h₂ h₃]

theorem priceOf_on (ν : Channel.State) (X : ℝ) (h : Q ⊆ U \ (J ∪ P))
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On (J ∪ P) D A (priceOf β ν X U J P Q D A) := by
  intro p q h₁ h₂ h₃
  rw [priceOf, priceOf, Budget.Trial.Magnetic.integral_reading_density ν X D A p h,
    Budget.Trial.Magnetic.integral_reading_density ν X D A q h]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  exact congrArg₂ (· * ·) (next_on ν X _ Q hd ha e p q h₁ h₂ h₃)
    (contrast_on ν X J P Q hd ha (p := p) (q := q) h₁ h₂ h₃ e)

local notation "H₀" => Magnetic.labels (White.labels J D) A
local notation "L" => Magnetic.old (truth P)
local notation "R" => Magnetic.old (truth Q)

theorem cmi_price (hν : ResamplesWindow β U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P))
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    Integrable (priceOf β ν X U J P Q D A) (Magnetic.law ν X A) ∧
      (∫ p, priceOf β ν X U J P Q D A p ∂Magnetic.law ν X A) =
        cmi (Magnetic.H ν X) L H₀ R := by
  have he := Budget.Trial.Magnetic.cmi_divergence hν X hp hj hd ha hq
  let f := fun p => Substitute.divergence (reference 2 Q)
    (Budget.Trial.Magnetic.nextDensity β ν X U (J ∪ P) D A p Q) (Budget.Trial.Magnetic.nextDensity β ν X U J D A p Q)
  have h : priceOf β ν X U J P Q D A = f := by
    funext p
    rw [priceOf, Budget.Trial.Magnetic.integral_reading_density ν X D A p hq]
    refine Eq.trans ?_ (Budget.Trial.Magnetic.angleCost_eq (β := β) ν X D A p hq)
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [h]
  exact ⟨he.1,he.2.symm⟩

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
