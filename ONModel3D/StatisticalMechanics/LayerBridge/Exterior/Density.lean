module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Kernel
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Integral
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Marginal
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Record

/-! Identify the joint density against the product with the true
unconditional window marginal. Its relative entropy is exactly the mean
cost of the conditional windows, os/vector/surface.md, lines 98–105. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory LayerBridge.Surface
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem joint_density (hμ : ResamplesWindow β B μ) (h : B ⊆ Ω) :
    joint β Ω B μ = (independent B μ).withDensity (fun z => ENNReal.ofReal (ratio β Ω B μ z)) := by
  have hc := continuous_ratio β Ω B μ
  have hfin : IsFiniteMeasure
      ((independent B μ).withDensity (fun z => ENNReal.ofReal (ratio β Ω B μ z))) :=
    isFiniteMeasure_withDensity_ofReal
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)).hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_joint β Ω B μ F.continuous,integral_withDensity_eq_integral_toReal_smul
    hc.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (ratio_pos _ _ _ _ _).le,smul_eq_mul,mul_comm _ (F _)]
  rw [independent,integral_prod (fun z => F z * ratio β Ω B μ z) ((F.continuous.mul hc).integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  exact (integral_ratio hμ Ω σ (updates_kernel β h σ).window
    (⟨fun η => F (σ,η),continuous_curry σ F.continuous⟩ : C(Pattern N B,ℝ))).symm

theorem joint_cost (hμ : ResamplesWindow β B μ) (h : B ⊆ Ω) :
    InformationTheory.klDiv (joint β Ω B μ) (independent B μ) =
      ENNReal.ofReal (∫ σ, Lateral.entropy β B (updateLaw β Ω σ) μ ∂μ.toMeasure) := by
  rw [klDiv_eq_log (continuous_ratio _ _ _ _) (ratio_pos _ _ _ _) (joint_density hμ h),
    integral_joint β Ω B μ (continuous_log_ratio β Ω B μ)]
  simp only [log_ratio]

theorem information_le {A : Type*} [MeasurableSpace A] {O : SpinConfiguration N → A}
    (h : B ⊆ Ω) (hμ : InRegion β Ω μ) (ho : Measurable O) (hd : DependsOn O (Ω : Set Site)ᶜ)
    {C : ℝ} (hc : ∀ σ, Lateral.entropy β B (updateLaw β Ω σ) μ ≤ C) :
    information B μ O ≤ ENNReal.ofReal C := by
  refine (information_le_joint B (hμ _ (Finset.Subset.refl _)) ho hd).trans ?_
  rw [joint_cost (hμ _ h).window h]
  have hi := (continuous_entropy β B μ).comp (continuous_updateLaw N β Ω)
  exact ENNReal.ofReal_le_ofReal ((integral_mono
    (hi.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _)
    hc).trans_eq (by simp))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
