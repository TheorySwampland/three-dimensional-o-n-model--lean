module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.CommonAmplitude
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AxialForm
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.AxialRotation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WallPlanar

/-! The stabilizer of the magnetization leaves only two amplitudes.
The bounds hold at the given temperature. They do not assert that the
longitudinal coefficient vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Critical (RealTest)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β m α ℓ : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {μ : FieldLaw N} {R : ℕ → Scale} {A : LinearMap.BilinForm ℝ (SpinSpace N)} {e : Spin N}

def axialPair (e : Spin N) (α ℓ : ℝ) (b c : SpinSpace N) : ℝ :=
  α * ⟪transverse e b,transverse e c⟫_ℝ + ℓ * (⟪b,e.val⟫_ℝ * ⟪e.val,c⟫_ℝ)

structure AxialAmplitude (ν : ProbabilityMeasure (SpinConfiguration N))
    (e : Spin N) (α ℓ : ℝ) : Prop where
  limit : ∀ {R : ℕ → Scale} {μ : FieldLaw N}, Tendsto R atTop atTop →
    HasFieldLimit atTop (fun n => ν.map (fluctuation (magnetization ν) (R n))) μ →
      HasNewtonPairs μ (axialPair e α ℓ)

theorem axialPair_axis (e : Spin N) (α ℓ : ℝ) : axialPair e α ℓ e.val e.val = ℓ := by
  have hz : transverse e e.val = 0 := by simpa using transverse_axis e 1
  simp [axialPair,hz]

theorem axialPair_perp {b : SpinSpace N} (hb : ‖b‖ = 1) (ht : transverse e b = b) :
    axialPair e α ℓ b b = α := by
  have ho := inner_transverse e b
  rw [ht] at ho
  simp [axialPair,ht,ho,hb]

theorem CommonAmplitude.invariant (h : CommonAmplitude ν A)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (hu : rotateLaw U ν = ν)
    (b : SpinSpace N) : A (U b) (U b) = A b b := by
  obtain ⟨R,μ,hR,hl⟩ := exists_centered_limit he hβ
  obtain ⟨f,hf,hp⟩ := exists_energy_probe
  apply mul_right_cancel₀ hp.ne'
  rw [← h.energy hR hl _ f hf,← h.energy hR hl b f hf]
  exact integral_direction_rotate hl U hu b _

theorem exists_axialAmplitude (hN : 2 ≤ N.val)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hmag : magnetization ν = m • e.val)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hu : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, U e.val = e.val → rotateLaw U ν = ν) :
    ∃ α ℓ : ℝ, β * α ∈ Set.Icc (m^2) 1 ∧ β * ℓ ∈ Set.Icc 0 1 ∧ AxialAmplitude ν e α ℓ := by
  obtain ⟨A,h⟩ := exists_commonAmplitude he hβ hr
  obtain ⟨α,hα⟩ := exists_axialForm hN e A h.symm (fun U hU => h.invariant he hβ U (hu U hU))
  have heq (b c) : A b c = axialPair e α (A e.val e.val) b c := hα b c
  refine ⟨α,A e.val e.val,?_,?_,⟨?_⟩⟩
  · obtain ⟨b,hb,ht⟩ := exists_unit_transverse hN e
    have hi := h.interval he hβ hmag b
    rw [heq,axialPair_perp hb ht,ht,hb,mul_one,one_pow] at hi
    exact hi
  · have hi := h.interval he hβ hmag e.val
    exact ⟨(sq_nonneg _).trans hi.1,by simpa using hi.2⟩
  · intro R μ hR hl b c f g
    exact (h.limit hR hl b c f g).trans (congrArg (· * newtonPair f g) (heq b c))

theorem exists_axialAmplitude_two {ν : ProbabilityMeasure (SpinConfiguration 2)} {e : Spin 2}
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hmag : magnetization ν = m • e.val) :
    ∃ α ℓ : ℝ, β * α ∈ Set.Icc (m^2) 1 ∧ β * ℓ ∈ Set.Icc 0 1 ∧ AxialAmplitude ν e α ℓ :=
  exists_axialAmplitude (by decide) he hβ hmag (reflectionPositive_two hβ he)
    (rotateLaw_two_of_fix hβ he hmag)

theorem AxialAmplitude.tendsto (h : AxialAmplitude ν e α ℓ)
    (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (b c : SpinSpace N) (f g : RealTest) :
    Tendsto (fun r : Scale => ∫ σ, fluctuation (magnetization ν) r σ (directionTest b f) *
      fluctuation (magnetization ν) r σ (directionTest c g) ∂ν.toMeasure)
      atTop (𝓝 (axialPair e α ℓ b c * newtonPair f g)) :=
  tendsto_pair_of_common he hβ _ _ _ fun hR hl => h.limit hR hl b c f g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
