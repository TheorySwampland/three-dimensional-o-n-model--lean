module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CommonPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.MomentFull
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.NewtonVector
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AmplitudeUpper

/-! One symmetric form controls all sequential field limits. It is
determined by any one of them. Every two-point reading therefore
converges on the full directed set of positive real scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest projectTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ : FieldLaw N} {R : ℕ → Scale} {A D : LinearMap.BilinForm ℝ (SpinSpace N)} {e : Spin N}

structure CommonAmplitude (ν : ProbabilityMeasure (SpinConfiguration N))
    (A : LinearMap.BilinForm ℝ (SpinSpace N)) : Prop where
  symm : A.IsSymm
  limit : ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
    HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
      HasNewtonPairs μ (fun b c => A b c)

def vectorPair (A : LinearMap.BilinForm ℝ (SpinSpace N)) (f g : SpinTest N) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
    newtonPair (projectTest i f) (projectTest j g)

theorem exists_centered_limit_of_infrared (he : InfraredControl β ν) (hβ : 0 < β) :
    ∃ (R : ℕ → Scale) (μ : FieldLaw N), Tendsto R atTop atTop ∧
      HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ := by
  obtain ⟨r,hr⟩ := exists_seq_tendsto (atTop : Filter Scale)
  obtain ⟨k,μ,hk,hl⟩ := exists_fluctuation_limit_subseq_of_infrared he hβ rfl hr
  exact ⟨_,μ,hr.comp hk.tendsto_atTop,hl⟩

theorem exists_commonAmplitude_of_infrared (he : InfraredControl β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ A, CommonAmplitude ν A := by
  obtain ⟨M,hM⟩ := exists_common_newtonPairs he hβ hr
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit_of_infrared he hβ
  obtain ⟨A,hs,ha⟩ := exists_amplitudeForm (M := M) (μ := μ) (fun n f => (hl.2 n f).1)
    (fun b c f g _ _ => hM hR hl b c f g)
  refine ⟨A,hs,?_⟩
  intro R' μ' hR' hl' b c f g
  simpa only [ha] using hM hR' hl' b c f g

theorem CommonAmplitude.unique_of_infrared (h : CommonAmplitude ν A) (h' : CommonAmplitude ν D)
    (he : InfraredControl β ν) (hβ : 0 < β) : A = D := by
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit_of_infrared he hβ
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  ext b c
  have hz := (h.limit hR hl b c (negativeLaplace f) (negativeLaplace f)).symm.trans
    (h'.limit hR hl b c _ _)
  rw [newtonPair,integral_negativeLaplace_newton_energy f hf] at hz
  exact mul_right_cancel₀ hp.ne' hz

theorem CommonAmplitude.vector (h : CommonAmplitude ν A) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (f g : SpinTest N) :
    (∫ ω, ω f * ω g ∂μ.toMeasure) = vectorPair A f g :=
  integral_pair_of_direction (fun n u => (hl.2 n u).1) _ (h.limit hR hl) f g

theorem CommonAmplitude.tendsto_of_infrared (h : CommonAmplitude ν A)
    (he : InfraredControl β ν) (hβ : 0 < β) (f g : SpinTest N) :
    Tendsto (fun r : Scale => ∫ σ, fluctuation (magnetization ν) r σ f *
      fluctuation (magnetization ν) r σ g ∂ν.toMeasure) atTop (𝓝 (vectorPair A f g)) :=
  tendsto_pair_of_common_of_infrared he hβ f g _ fun hR hl => h.vector hR hl f g

theorem CommonAmplitude.energy (h : CommonAmplitude ν A) (hR : Tendsto R atTop atTop)
    (hl : HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ)
    (b : SpinSpace N) (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    (∫ ω, (ω (directionTest b (negativeLaplace f)))^2 ∂μ.toMeasure) =
      A b b * gradientEnergy f := by
  simp only [sq]
  rw [h.limit hR hl,newtonPair,integral_negativeLaplace_newton_energy f hf]

theorem exists_centered_limit (he : IsErgodicGibbsState β ν) (hβ : 0 < β) :
    ∃ (R : ℕ → Scale) (μ : FieldLaw N), Tendsto R atTop atTop ∧
      HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ :=
  exists_centered_limit_of_infrared (InfraredControl.of_ergodic he hβ) hβ

theorem exists_commonAmplitude (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hr : IsReflectionPositiveState ν.toMeasure) :
    ∃ A, CommonAmplitude ν A :=
  exists_commonAmplitude_of_infrared (InfraredControl.of_ergodic he hβ) hβ hr

theorem CommonAmplitude.unique (h : CommonAmplitude ν A) (h' : CommonAmplitude ν D)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) : A = D :=
  h.unique_of_infrared h' (InfraredControl.of_ergodic he hβ) hβ

theorem CommonAmplitude.tendsto (h : CommonAmplitude ν A)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (f g : SpinTest N) :
    Tendsto (fun r : Scale => ∫ σ, fluctuation (magnetization ν) r σ f *
      fluctuation (magnetization ν) r σ g ∂ν.toMeasure) atTop (𝓝 (vectorPair A f g)) :=
  h.tendsto_of_infrared (InfraredControl.of_ergodic he hβ) hβ f g

theorem CommonAmplitude.interval (h : CommonAmplitude ν A)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hmag : magnetization ν = m • e.val)
    (b : SpinSpace N) :
    β * A b b ∈ Set.Icc ((m * ‖transverse e b‖)^2) (‖b‖^2) := by
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit he hβ
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  have hw := laplace_interval he.2.1 he.1 hβ hmag hR (hmag ▸ hl) b f hf
  rw [h.energy hR hl b f hf,← mul_assoc,mul_comm (gradientEnergy f) (‖b‖^2)] at hw
  exact ⟨(mul_le_mul_iff_left₀ hp).mp hw.1,(mul_le_mul_iff_left₀ hp).mp hw.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
