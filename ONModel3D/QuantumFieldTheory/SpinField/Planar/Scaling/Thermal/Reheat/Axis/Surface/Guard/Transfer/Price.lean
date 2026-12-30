module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Contrast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Density
import ONModel3D.StatisticalMechanics.CenterPlane.PinOrder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Quarter.Density

/-! A comparison of nonnegative local spin tests also controls
the joint likelihood and the expected posterior divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Finset NonGaussian
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {β : ℝ} {ν μ : Channel.State} {U V J W P Z : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

open Detect.Window.Ramp.Shell.Fisher (priceOf measurable_priceOf priceOf_on priceOf_nonneg cmi_price)
open Detect.Window.Ramp.Budget.Trial.Magnetic (nextDensity)
open Magnetic (old labels)
open Substitute (divergence)

theorem actual_le (hν : ResamplesWindow β U ν) (hμ : ResamplesWindow β U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (σ : Channel.Field) :
    Detect.Window.Ramp.Budget.actual β ν U σ ≤ M * Detect.Window.Ramp.Budget.actual β μ U σ := by
  have : (reference 2 U).IsOpenPosMeasure :=
    Measure.pi.isOpenPosMeasure (fun _ : ↥U => sphereLaw 2)
  refine CenterPlane.le_of_density_tests (reference 2 U)
    (windowDensity 2 U (β,ν)).continuous
    ((continuous_const (y := M)).mul (windowDensity 2 U (β,μ)).continuous)
    ?_ (LayerBridge.Exterior.read U σ)
  intro F hF
  have hh := h (observe F) (observe F).continuous (fun _ => hF _) (Quarter.observe_depends hv F)
  rw [integral_windowDensity hν,integral_windowDensity hμ] at hh
  rw [← integral_const_mul] at hh
  exact hh.trans_eq (integral_congr_ae (ae_of_all _ fun x => mul_left_comm M (F x) _))

theorem weight_le (hν : ResamplesWindow β U ν) (hμ : ResamplesWindow β U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag)
    (p : Magnetic.Sample) :
    Detect.Window.Ramp.Budget.Trial.Magnetic.weight β ν X U D A p ≤ M * Detect.Window.Ramp.Budget.Trial.Magnetic.weight β μ X U D A p := by
  unfold Detect.Window.Ramp.Budget.Trial.Magnetic.weight Detect.Window.Ramp.White.weight
  rw [← mul_assoc M,← mul_assoc M]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (actual_le hν hμ hv h p.1.1) (Real.exp_pos _).le)
    (Magnetic.factor_pos ..).le

theorem law_le (X : ℝ) (hM : 0 ≤ M)
    (hν : ResamplesWindow β U ν) (hμ : ResamplesWindow β U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) {f : Magnetic.Sample → ℝ≥0∞}
    (hf : Measurable f) (ho : Magnetic.On U D A f) :
    (∫⁻ p, f p ∂Magnetic.law ν X A) ≤
      ENNReal.ofReal M * ∫⁻ p, f p ∂Magnetic.law μ X A := by
  rw [Detect.Window.Ramp.Budget.Trial.Magnetic.full X hν hd ha hf ho,Detect.Window.Ramp.Budget.Trial.Magnetic.full X hμ hd ha hf ho,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  have he := ENNReal.ofReal_le_ofReal (weight_le hν hμ hv h X D A p)
  rw [ENNReal.ofReal_mul hM] at he
  rw [mul_left_comm]
  exact mul_le_mul_right he (f p)

theorem mean_le (X : ℝ) (hM : 0 ≤ M)
    (hν : ResamplesWindow β U ν) (hμ : ResamplesWindow β U μ)
    (hv : U ⊆ V) (h : Dominates ν μ V M) (hd : ∀ j ∈ D, j.1 ∈ U)
    (ha : ∀ j ∈ A, j.2.1 ⊆ U) {f : Magnetic.Sample → ℝ}
    (hf : Measurable f) (ho : Magnetic.On U D A f) (hp : ∀ p, 0 ≤ f p)
    (hi : Integrable f (Magnetic.law μ X A)) :
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤ M * ∫ p, f p ∂Magnetic.law μ X A := by
  have hh := law_le X hM hν hμ hv h hd ha hf.ennreal_ofReal
    (fun p q h₁ h₂ h₃ => congrArg ENNReal.ofReal (ho p q h₁ h₂ h₃))
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    ← ENNReal.ofReal_mul hM] at hh
  have hi' : Integrable f (Magnetic.law ν X A) :=
    ⟨hf.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ hp)] at hh
  exact ⟨hi',(ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (integral_nonneg hp))).mp hh⟩

theorem price (X : ℝ) (hM : 0 ≤ M) (hν : ResamplesWindow β U ν)
    (hμ : ResamplesWindow β U μ) (hv : U ⊆ V) (h : Dominates ν μ V M)
    (hw : W ⊆ U) (hj : J ⊆ U) (hp : P ⊆ U \ (J ∪ W))
    (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U) :
    let f := fun p => divergence (reference 2 P)
      (nextDensity β μ X U (J ∪ W) D A p P) (nextDensity β μ X U J D A p P)
    Integrable f (Magnetic.law ν X A) ∧
      (∫ p, f p ∂Magnetic.law ν X A) ≤
        M * cmi (Magnetic.H μ X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) := by
  intro f
  obtain ⟨hi,he⟩ := cmi_price X hμ hj hw hp hd ha
  have ho : Magnetic.On U D A (priceOf β μ X U J W P D A) := by
    intro p q h₁ h₂ h₃
    exact priceOf_on (β := β) μ X hp hd ha p q (fun i h' => h₁ i (union_subset hj hw h')) h₂ h₃
  have heq : priceOf β μ X U J W P D A = f := by
    funext p
    rw [priceOf,Detect.Window.Ramp.Budget.Trial.Magnetic.integral_reading_density (β := β) μ X D A p hp]
    refine Eq.trans ?_ (Detect.Window.Ramp.Budget.Trial.Magnetic.angleCost_eq (β := β) μ X D A p hp)
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
  rw [← heq,← he]
  exact mean_le X hM hν hμ hv h hd ha (measurable_priceOf (β := β) μ X D A hp) ho
    (fun p => priceOf_nonneg (β := β) μ X D A p hp) hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer
end
