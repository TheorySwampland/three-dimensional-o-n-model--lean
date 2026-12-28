module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Test

/-! Endpoint total variation tested by a common local update.
A stationary update keeps the second window fixed. The comparison
uses only bounded real tests on the first window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory Critical NonGaussian StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open scoped ProbabilityTheory

variable {μ : Measure (SpinConfiguration 2)} [IsProbabilityMeasure μ]
    {K : SpinConfiguration 2 → ProbabilityMeasure (SpinConfiguration 2)}
    {A B : Finset Site} {W : Observable} {D c C : ℝ}

theorem gap_test (μ : Measure (SpinConfiguration 2)) [IsProbabilityMeasure μ]
    (A B : Finset Site) :
    ∃ f : SpinConfiguration 2 → SpinConfiguration 2 → ℝ,
      Test (Function.uncurry f) 1 ∧
      (∀ τ, DependsOn (fun σ => f σ τ) (A : Set Site)) ∧
      (∀ σ, DependsOn (f σ) (B : Set Site)) ∧
      gap μ A B = (∫ σ, f σ σ ∂μ) - ∫ τ, ∫ σ, f σ τ ∂μ ∂μ := by
  let κ := Kernel.const Unit (jointSpins μ A B)
  let η := Kernel.const Unit (separateSpins μ A B)
  have hA := (continuous_read (N := 2) A).measurable
  have hB := (continuous_read (N := 2) B).measurable
  have : IsFiniteMeasure (jointSpins μ A B) := by unfold jointSpins; infer_instance
  have : IsFiniteMeasure (separateSpins μ A B) := by unfold separateSpins; infer_instance
  have : IsFiniteKernel κ := by unfold κ; infer_instance
  have : IsFiniteKernel η := by unfold η; infer_instance
  let g := Variation.sign κ η ()
  have hg : Test g 1 := (Variation.sign_test κ η).comp measurable_prodMk_left
  let f := fun σ τ => g (read A σ,read B τ)
  refine ⟨f,hg.comp (hA.prodMap hB),fun τ σ σ' he => ?_,
    fun σ τ τ' he => ?_,?_⟩
  · have hv : read A σ = read A σ' := funext fun i => he i i.property
    simp only [f,hv]
  · have hv : read B τ = read B τ' := funext fun i => he i i.property
    simp only [f,hv]
  · have he : gap μ A B = (∫ x, g x ∂jointSpins μ A B) -
        ∫ x, g x ∂separateSpins μ A B :=
      Variation.sign_eq κ η ()
    rw [he,jointSpins,separateSpins,Measure.map_prod_map _ _ hA hB,
      integral_map_of_stronglyMeasurable (hA.prodMk hB) hg.1.stronglyMeasurable,
      integral_map_of_stronglyMeasurable (hA.prodMap hB) hg.1.stronglyMeasurable]
    exact congrArg (_ - ·) (integral_prod_symm (Function.uncurry f)
      ((hg.comp (hA.prodMap hB)).integrable (μ.prod μ)))

/-- Stationarity on all bounded tests implies integrability of every
updated bounded test, even before choosing a kernel presentation. -/
private theorem update_integrable
    (hu : ∀ {G : Observable} {d : ℝ}, Test G d →
      (∫ σ, ∫ τ, G τ ∂(K σ).toMeasure ∂μ) = ∫ σ, G σ ∂μ)
    (hW : Test W D) : Integrable (fun σ => ∫ τ, W τ ∂(K σ).toMeasure) μ := by
  let b := |D| + 1
  let G (σ) := W σ + b
  have hg : Test G (D+|b|) := ⟨hW.1.add measurable_const, fun σ =>
    (abs_add_le _ _).trans (add_le_add (hW.2 σ) le_rfl)⟩
  have he : 1 ≤ ∫ σ, G σ ∂μ := by
    have hl : (∫ _ : SpinConfiguration 2, (1:ℝ) ∂μ) = 1 := by simp
    refine hl.ge.trans (integral_mono (integrable_const _) (hg.integrable _) (fun σ => ?_))
    unfold G b
    linarith only [(neg_le_abs (W σ)).trans ((hW.2 σ).trans (le_abs_self D))]
  have hi : Integrable (fun σ => ∫ τ, G τ ∂(K σ).toMeasure) μ := by
    by_contra hn
    have hy := hu hg
    rw [integral_undef hn] at hy
    exact (zero_lt_one.trans_le he).ne hy
  refine (hi.sub (integrable_const b)).congr (Filter.Eventually.of_forall fun σ => ?_)
  dsimp only [G,Pi.sub_apply]
  rw [integral_add (hW.integrable _) (integrable_const _), integral_const, probReal_univ,
    one_smul,add_sub_cancel_right]

private theorem step
    (hu : ∀ {G : Observable} {d : ℝ}, Test G d →
      (∫ σ, ∫ τ, G τ ∂(K σ).toMeasure ∂μ) = ∫ σ, G σ ∂μ)
    (hW : Test W D) {f : Observable} (hf : Test f 1)
    (σ : SpinConfiguration 2)
    (h : ∀ τ, (∫ x, f x ∂(K σ).toMeasure) - (∫ x, f x ∂(K τ).toMeasure) ≤
      c * (C + (∫ x, W x ∂(K σ).toMeasure) + ∫ x, W x ∂(K τ).toMeasure)) :
    (∫ x, f x ∂(K σ).toMeasure) - (∫ x, f x ∂μ) ≤
      c * (C + (∫ x, W x ∂(K σ).toMeasure) + ∫ x, W x ∂μ) := by
  have h₁ := update_integrable hu hW
  have h₂ := update_integrable hu hf
  have hh := integral_mono ((integrable_const _).sub h₂)
    (((integrable_const _).add h₁).const_mul c) h
  rw [integral_sub' (integrable_const _) h₂, integral_const_mul,
    integral_add' (integrable_const _) h₁, integral_const,integral_const,probReal_univ,
    one_smul,one_smul,hu hf,hu hW] at hh
  exact hh

theorem gap_le_of_update
    (hu : ∀ {G : Observable} {d : ℝ}, Test G d →
      (∫ σ, ∫ τ, G τ ∂(K σ).toMeasure ∂μ) = ∫ σ, G σ ∂μ)
    (hs : ∀ σ, ∀ᵐ τ ∂(K σ).toMeasure, ∀ x ∈ B, τ x = σ x)
    (hW : Test W D)
    (h : ∀ σ τ, ∀ {f : Observable}, Test f 1 → DependsOn f (A : Set Site) →
      (∫ x, f x ∂(K σ).toMeasure) - (∫ x, f x ∂(K τ).toMeasure) ≤
        c * (C + (∫ x, W x ∂(K σ).toMeasure) + ∫ x, W x ∂(K τ).toMeasure)) :
    gap μ A B ≤ c * (C + 2 * ∫ x, W x ∂μ) := by
  obtain ⟨f,hf,ha,hb,hg⟩ := gap_test μ A B
  have hd : Test (fun σ => f σ σ) 1 :=
    hf.comp (measurable_id.prodMk measurable_id)
  have he (σ) : (∫ τ, f τ τ ∂(K σ).toMeasure) = ∫ τ, f τ σ ∂(K σ).toMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [hs σ] with τ ht
    exact hb τ ht
  have ht : Test (fun τ => ∫ σ, f σ τ ∂μ) 1 :=
    ⟨(hf.1.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable,fun τ =>
      (show Test (fun σ => f σ τ) 1 from hf.comp measurable_prodMk_right).mean μ⟩
  have hh (σ) : (∫ τ, f τ τ ∂(K σ).toMeasure) - (∫ τ, f τ σ ∂μ) ≤
      c * (C + (∫ x, W x ∂(K σ).toMeasure) + ∫ x, W x ∂μ) := by
    rw [he]
    exact step hu hW (hf.comp measurable_prodMk_right) σ (fun τ => h σ τ
      (hf.comp measurable_prodMk_right) (ha σ))
  have h₁ := update_integrable hu hW
  have h₂ := update_integrable hu hd
  have h₃ := (integrable_const C).add h₁
  have hl := integral_mono (h₂.sub (ht.integrable μ))
    ((h₃.add (integrable_const (∫ x, W x ∂μ))).const_mul c) hh
  rw [integral_sub' h₂ (ht.integrable μ), integral_const_mul,
    integral_add' h₃ (integrable_const _),integral_add' (integrable_const C) h₁,
    integral_const,integral_const,probReal_univ,one_smul,one_smul,hu hd,hu hW] at hl
  rw [hg,two_mul,← add_assoc]
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
