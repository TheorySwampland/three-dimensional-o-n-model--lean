module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Limit
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Reading

/-! The spin spectrum of an ordered phase has a Newton coefficient at zero
momentum. It is the amplitude of the transverse free field and lies between the
squared magnetization and one in units of the inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness

open Filter MeasureTheory Amplitude
open QuantumFieldTheory.SpinField.OrderedPhase
open scoped InnerProductSpace Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- A Newton covariance of the scaling limit is read off the regular symbol
of the lattice kernel, uniformly over the directions of the momentum. -/
theorem tendsto_symbol_of_moment (ht : IsTranslationInvariant ν) {u v : SpinSpace N}
    {F : Momentum → ℂ} (h : HasSymbol (spinKernel ν u v) 0 F) (hr : IsScaleRegular 1 F) {a : ℝ}
    (hl : ∀ f g, Tendsto (fun R : Scale => moment ν u v R f g) atTop (𝓝 (a * newtonPair f g))) :
    Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 (a : ℂ)) := by
  refine tendsto_of_average h.1 hr fun φ hR => ?_
  rw [mass, ← Complex.ofReal_mul]
  exact (tendsto_reading hl φ).congr' (hR.mono fun R hR => (average_eq_reading ht h hR).symm)

/-- For one component the projector vanishes and the conclusion only says that
the spectrum has no Newton singularity. -/
theorem exists_spinAmplitude (hβ : 0 < β) (hν : IsPhase β ν) (hs : HasSpinSymbols ν)
    (e : Spin N) (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    ∃ A : ℝ, 0 < A ∧ spontaneousMagnetization N β ^ 2 ≤ β * A ∧ β * A ≤ 1 ∧
      HasSpinAmplitude ν e A := by
  obtain ⟨A, hA, hl, hh, hlim⟩ := exists_tendsto_moment hβ hν e hm he
  refine ⟨A, hA, hl, hh, fun u v => ?_⟩
  obtain ⟨F, hF, hr⟩ := hs u v
  exact ⟨F, hF, tendsto_symbol_of_moment hν.stationary hF hr (hlim u v)⟩

/-- An ordered phase with regular spin symbols has a transverse amplitude. -/
theorem hasSpinAmplitude {N : ℕ+} (_hN : 2 ≤ N.val) {β : ℝ} (hβ : 0 < β)
    {ν : ProbabilityMeasure (SpinConfiguration N)} (hν : IsPhase β ν) (hs : HasSpinSymbols ν)
    (e : Spin N) (hm : 0 < spontaneousMagnetization N β)
    (he : magnetization ν = spontaneousMagnetization N β • e.val) :
    ∃ A : ℝ, 0 < A ∧ spontaneousMagnetization N β ^ 2 ≤ β * A ∧ β * A ≤ 1 ∧
      HasSpinAmplitude ν e A :=
  exists_spinAmplitude hβ hν hs e hm he

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness
end
