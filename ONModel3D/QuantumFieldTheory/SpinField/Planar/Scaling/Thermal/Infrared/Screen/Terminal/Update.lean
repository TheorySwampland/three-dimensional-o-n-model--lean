module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Terminal
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Influence

/-! Gibbs updates turn an interior observation into a test on the true separating face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
open Finset LayerBridge.Surface
open scoped Classical
open LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2
variable {β : ℝ} {ν : ProbabilityMeasure Ω} {W A B V : Finset Site}
    {F G : Ω → ℝ}

def update (β : ℝ) (W : Finset Site) (F : Ω → ℝ) (σ : Ω) :=
  ∫ τ, F τ ∂(updateLaw β W σ).toMeasure

theorem test_update (β : ℝ) (W : Finset Site) (hf : Test F 1) :
    Test (update β W F) 1 :=
  ⟨(StronglyMeasurable.integral_kernel (κ := specification 2 β W)
    hf.1.stronglyMeasurable).measurable,fun _ => hf.mean _⟩

theorem update_eq (β : ℝ) (W : Finset Site) (hf : Measurable F) (σ : Ω) :
    update β W F σ = ∫ y, F (fillRegion W σ y) * conditionalDensity β W σ y ∂reference 2 W := by
  rw [update, updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (continuous_fill W σ).measurable.aemeasurable hf.aestronglyMeasurable,integral_patternLaw]
  simp only [finiteExpectation,conditionalDensity,← mul_div_assoc,integral_div]

theorem update_mul (hν : IsFreeBoundaryState β ν) (W : Finset Site)
    (hf : Test F 1) (hg : Test G 1) (ho : ∀ σ y, G (fillRegion W σ y) = G σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) = ∫ σ, update β W F σ * G σ ∂ν.toMeasure := by
  have hu := inRegion_of_gibbs (free_isGibbs hν) W W (Finset.Subset.refl _)
  rw [hu.integral ((hf.mul hg).integrable _)]
  exact integral_congr_ae (.of_forall fun σ => by
    change update β W (fun τ => F τ * G τ) σ = _
    simp only [update_eq β W (hf.mul hg).1,update_eq β W hf.1,ho,
      mul_right_comm (F _) (G σ),integral_mul_const])

theorem update_face (β : ℝ) (hf : Measurable F) (ha : DependsOn F (A : Set Site))
    (hv : A ⊆ V) (hw : neighborhood V ⊆ V ∪ W) :
    DependsOn (update β V F) (W : Set Site) := by
  intro σ τ h
  let ρ := fillRegion V τ (fun i => σ i.val)
  have hh (i : Site) (hi : i ∈ neighborhood V) : σ i = ρ i := by
    by_cases hv : i ∈ V
    · simp [ρ,fillRegion,hv]
    simpa only [ρ,fillRegion,dite_eq_right hv] using h i ((mem_union.mp (hw hi)).resolve_left hv)
  have he (η : Pattern 2 V) : F (fillRegion V σ η) = F (fillRegion V τ η) :=
    ha fun i hi => by simp only [fillRegion,dite_eq_left (hv hi)]
  have hw' : weight β V (fun i => (σ i).val) = weight β V (fun i => (τ i).val) := by
    funext η
    refine (PhaseDiagram.weight_eq_of_neighborhood hh β η).trans ?_
    have hρ : fillRegion V ρ η = fillRegion V τ η := by
      funext i
      by_cases hi : i ∈ V <;> simp [ρ,fillRegion,hi]
    rw [weight_fill,weight_fill,hρ]
  rw [update_eq β V hf,update_eq β V hf]
  simp only [conditionalDensity,he,hw']

def Projects (ν : ProbabilityMeasure Ω) (W : Finset Site) (F K : Ω → ℝ) : Prop :=
  ∀ H : Ω → ℝ, Test H 1 → DependsOn H (W : Set Site) →
    (∫ σ, F σ * H σ ∂ν.toMeasure) = ∫ σ, K σ * H σ ∂ν.toMeasure

theorem split (hν : IsFreeBoundaryState β ν) (hv : A ⊆ V)
    (hw : neighborhood V ⊆ V ∪ W) (hd : Disjoint V (B ∪ W))
    (hf : Test F 1) (ha : DependsOn F (A : Set Site))
    (hg : Test G 1) (hb : DependsOn G (B : Set Site))
    {K : Ω → ℝ} (hk : Test K 1) (hn : DependsOn K (W : Set Site)) :
    (Projects ν W G K → (∫ σ, F σ * G σ ∂ν.toMeasure) =
      ∫ σ, F σ * K σ ∂ν.toMeasure) ∧
    (Projects ν W F K → (∫ σ, G σ * F σ ∂ν.toMeasure) =
      ∫ σ, G σ * K σ ∂ν.toMeasure) := by
  have ho (σ : Ω) (y : Pattern 2 V) (i : Site) (hi : i ∈ B ∪ W) :
      fillRegion V σ y i = σ i :=
    dite_eq_right (show i ∉ V from disjoint_left.mp hd.symm hi)
  have hu := update_mul hν V hf hg fun σ y =>
    hb fun i hi => ho σ y i (mem_union_left _ hi)
  have ht := test_update β V hf
  have hd' := update_face β hf.1 ha hv hw
  constructor
  · intro h
    have hv' := update_mul hν V hf hk fun σ y =>
      hn fun i hi => ho σ y i (mem_union_right _ hi)
    rw [hu,hv']
    simpa only [mul_comm] using h _ ht hd'
  · intro h
    have eq (H : Ω → ℝ) (hh : Test H 1) (hdH : DependsOn H (W : Set Site)) :
        (∫ σ, update β V F σ * H σ ∂ν.toMeasure) = ∫ σ, K σ * H σ ∂ν.toMeasure :=
      (update_mul hν V hf hh (fun σ y =>
        hdH fun i hi => ho σ y i (mem_union_right _ hi))).symm.trans (h _ hh hdH)
    have h1 := eq _ ht hd'
    have h2 := eq _ hk hn
    have hu' := (ht.mul ht).integrable ν.toMeasure
    have hv' := (hk.mul ht).integrable ν.toMeasure
    have hu'' := (ht.mul hk).integrable ν.toMeasure
    have hv'' := (hk.mul hk).integrable ν.toMeasure
    have hz : ∫ σ, (update β V F σ - K σ)^2 ∂ν.toMeasure = 0 := by
      simp only [sq,sub_mul,mul_sub]
      rw [integral_sub (hu'.sub' hv') (hu''.sub' hv''),integral_sub hu' hv',
        integral_sub hu'' hv'',h1,h2,sub_self,sub_self,sub_zero]
    have hi : Integrable (fun σ => (update β V F σ - K σ)^2) ν.toMeasure := by
      simp only [sq,sub_mul,mul_sub]
      exact (hu'.sub' hv').sub' (hu''.sub' hv'')
    have hz' := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz
    rw [show (fun σ => G σ * F σ) = (fun σ => F σ * G σ) by funext σ; rw [mul_comm],hu]
    apply integral_congr_ae
    filter_upwards [hz'] with σ hσ
    have hσ' := sub_eq_zero.mp (sq_eq_zero_iff.mp hσ)
    rw [hσ',mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
