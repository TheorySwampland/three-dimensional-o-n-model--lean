module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AxialLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.GoldstoneReduction

/-! Once the axial covariance is known, a single longitudinal Laplacian
probe detects the unwanted coefficient. The Gaussian condition concerns
all vector tests of every cluster law, including degenerate directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open ProbabilityTheory

variable {N : ℕ+} {β m α ℓ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ : FieldLaw N} {R : ℕ → Scale} {e : Spin N}

def GaussianClusters (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
    HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
    ∀ f : SpinTest N, IsGaussian (μ.toMeasure.map (fun ω => ω f))

def LongitudinalZero (ν : ProbabilityMeasure (SpinConfiguration N)) (e : Spin N) : Prop :=
  Tendsto (fun r : Scale => ∫ σ, (fluctuation (magnetization ν) r σ
    (directionTest e.val (negativeLaplace Critical.plateau)))^2 ∂ν.toMeasure) atTop (𝓝 0)

theorem AxialAmplitude.longitudinal_limit (h : AxialAmplitude ν e α ℓ)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun r : Scale => ∫ σ, (fluctuation (magnetization ν) r σ
      (directionTest e.val (negativeLaplace f)))^2 ∂ν.toMeasure)
      atTop (𝓝 (ℓ * gradientEnergy f)) := by
  have ht := h.tendsto he hβ e.val e.val (negativeLaplace f) (negativeLaplace f)
  rw [axialPair_axis,newtonPair,integral_negativeLaplace_newton_energy f hf] at ht
  simpa only [sq] using ht

theorem AxialAmplitude.longitudinal_iff (h : AxialAmplitude ν e α ℓ)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) :
    LongitudinalZero ν e ↔ ℓ = 0 := by
  have ht := h.longitudinal_limit he hβ Critical.plateau Critical.plateauBump.hasCompactSupport
  constructor
  · intro hz
    exact (mul_eq_zero.mp (tendsto_nhds_unique ht hz)).resolve_right
      (gradientEnergy_pos Critical.plateau_ne_zero).ne'
  · intro hz
    rwa [hz,zero_mul] at ht

theorem AxialAmplitude.transverse (h : AxialAmplitude ν e α 0)
    (ht : IsTranslationInvariant ν) (hg : GaussianClusters ν)
    (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ) :
    IsTransverseFreeField e α μ := by
  refine ⟨fun f => ⟨hg hR hl f,integral_subseq_zero ht rfl hl f⟩,fun f g =>
    ⟨integrable_transverseKernel e f g,transverse_pair_of_direction
      (fun k u => (hl.2 k u).1) e α ?_ f g⟩⟩
  intro b c f g
  simpa only [axialPair,zero_mul,add_zero] using h.limit hR hl b c f g

theorem AxialAmplitude.goldstone_iff (h : AxialAmplitude ν e α ℓ)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hm : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (a : ℝ) (μ : FieldLaw N) (F : Scale → SpinConfiguration N → Field N),
      0 < a ∧ m^2 ≤ β*a ∧ β*a ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e a μ) ↔
      GaussianClusters ν ∧ LongitudinalZero ν e := by
  rw [goldstone_limit_iff_transverse N β hβ ν he m hm e hmag]
  simp only [← hmag]
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun {R μ} hR hl f => ((ha R hR μ hl).1 f).1,?_⟩
    let f := directionTest e.val (negativeLaplace Critical.plateau)
    have hh (x) : ∃ c : ℝ, f x = c • e.val := ⟨_,directionTest_apply _ _ _⟩
    have hlim := tendsto_pair_of_common he hβ f f 0 (by
      intro R μ hR hl
      apply integral_eq_zero_of_ae
      filter_upwards [longitudinal_ae_zero (ha R hR μ hl) hh] with ω hω
      rw [hω,zero_mul]
      rfl)
    simpa only [LongitudinalZero,f,sq] using hlim
  · rintro ⟨hg,hz⟩
    have hℓ := (h.longitudinal_iff he hβ).mp hz
    subst ℓ
    exact ⟨α,fun _ hR _ hl => h.transverse he.2.1 hg hR hl⟩

theorem goldstone_two_iff {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hm : 0 < m)
    (hmag : magnetization ν = m • e.val) :
    (∃ (α : ℝ) (μ : FieldLaw 2) (F : Scale → SpinConfiguration 2 → Field 2),
      0 < α ∧ m^2 ≤ β*α ∧ β*α ≤ 1 ∧
      (∀ r, IsFluctuation (m • e.val) r (F r)) ∧
      HasFieldLimit atTop (fun r => ν.map (F r)) μ ∧ IsTransverseFreeField e α μ) ↔
      GaussianClusters ν ∧ LongitudinalZero ν e := by
  obtain ⟨_,_,_,_,h⟩ := exists_axialAmplitude_two he hβ hmag
  exact h.goldstone_iff he hβ hm hmag

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
