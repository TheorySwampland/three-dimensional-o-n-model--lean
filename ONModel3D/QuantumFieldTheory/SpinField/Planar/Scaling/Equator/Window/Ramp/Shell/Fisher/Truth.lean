module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Mixture
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! Conditional information of a further true-spin window as the
average KL divergence between its two posterior marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher

open MeasureTheory Finset StatisticalMechanics InformationTheory UniqueCFT.Entropy
open Budget.Trial Budget.Trial.Magnetic
open LayerBridge.Exterior (read continuous_read)
open NonGaussian (betaChi)
open scoped ENNReal

variable {U J P Q : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ)

theorem measurable_priceOf (ν : Channel.State) (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    (h : Q ⊆ U \ (J ∪ P)) : Measurable (priceOf ν X U J P Q D A) := by
  have hm : Measurable (Function.uncurry (fun p => nextDensity ν X U (J ∪ P) D A p Q)) :=
    ((measurable_density ..).comp (measurable_fill Q)).div
      ((measurable_density ..).comp measurable_fst)
  unfold priceOf
  simp_rw [integral_reading_density ν X D A _ h]
  exact ((hm.mul (measurable_contrast ..)).stronglyMeasurable.integral_prod_right'
    (ν := reference 2 Q)).measurable

theorem next_on (ν : Channel.State) (X : ℝ) (J Q : Finset Site)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) (e : Pattern 2 Q) :
    On J D A (fun p => nextDensity ν X U J D A p Q e) := by
  intro p q h₁ h₂ h₃
  have he : ∀ i ∈ J ∪ Q, (fill Q (p,e)).1.1 i = (fill Q (q,e)).1.1 i := by
    intro i hi
    by_cases h : i ∈ Q
    · simp [fill,White.fill,fillRegion,h]
    simp [fill,White.fill,fillRegion,h,h₁ i ((mem_union.mp hi).resolve_right h)]
  change nextDensity ν X U J D A p Q e = nextDensity ν X U J D A q Q e
  rw [nextDensity,nextDensity,density_on ν X _ hd ha _ _ he h₂ h₃,
    density_on ν X _ hd ha p q h₁ h₂ h₃]

theorem priceOf_on (ν : Channel.State) (X : ℝ) (h : Q ⊆ U \ (J ∪ P))
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    On (J ∪ P) D A (priceOf ν X U J P Q D A) := by
  intro p q h₁ h₂ h₃
  rw [priceOf, priceOf, integral_reading_density ν X D A p h,
    integral_reading_density ν X D A q h]
  refine integral_congr_ae (ae_of_all _ fun e => ?_)
  exact congrArg₂ (· * ·) (next_on ν X _ Q hd ha e p q h₁ h₂ h₃)
    (contrast_on ν X J P Q hd ha (p := p) (q := q) h₁ h₂ h₃ e)

local notation "H₀" => Magnetic.labels (White.labels J D) A
local notation "L" => Magnetic.old (truth P)
local notation "R" => Magnetic.old (truth Q)

theorem cmi_price (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P))
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    Integrable (priceOf ν X U J P Q D A) (Magnetic.law ν X A) ∧
      (∫ p, priceOf ν X U J P Q D A p ∂Magnetic.law ν X A) =
        cmi (Magnetic.H ν X) L H₀ R := by
  have he := cmi_divergence hν X hp hj hd ha hq
  let f := fun p => Substitute.divergence (reference 2 Q)
    (nextDensity ν X U (J ∪ P) D A p Q) (nextDensity ν X U J D A p Q)
  have h : priceOf ν X U J P Q D A = f := by
    funext p
    rw [priceOf, integral_reading_density ν X D A p hq]
    refine Eq.trans ?_ (angleCost_eq ν X D A p hq)
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [h]
  exact ⟨he.1,he.2.symm⟩

theorem cmi_kl (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U)
    (hp : P ⊆ U) (hq : Q ⊆ U \ (J ∪ P))
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U) :
    (∫⁻ p, klDiv (Magnetic.reading ν X U (J ∪ P) D A p Q)
      (Magnetic.reading ν X U J D A p Q) ∂Magnetic.law ν X A) =
        ENNReal.ofReal (cmi (Magnetic.H ν X) L H₀ R) := by
  obtain ⟨hi,he⟩ := cmi_price X hν hj hp hq hd ha
  rw [← he, ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ fun p => priceOf_nonneg ν X D A p hq)]
  apply lintegral_congr
  exact fun p => priceOf_eq ν X D A p hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher
end
