module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Scalar

/-! A field with vanishing second moments has the deterministic zero law.
For the physical fluctuations the established subsequence theorem suffices
to pass from second moments alone to the full strong-dual field limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {v : SpinSpace N} {μ : FieldLaw N}

theorem fieldLaw_eq_zero_of_secondMoments
    (hI : ∀ f : SpinTest N, Integrable (fun ω : Field N => (ω f)^2) μ.toMeasure)
    (h0 : ∀ f : SpinTest N, (∫ ω, (ω f)^2 ∂μ.toMeasure) = 0) : μ = zeroLaw N := by
  apply fieldLaw_ext_of_map_eval
  intro f
  have hs := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hI f)).mp (h0 f)
  have he : (fun ω : Field N => ω f) =ᵐ[μ.toMeasure] fun _ => (0 : ℝ) := by
    filter_upwards [hs] with ω hω
    exact sq_eq_zero_iff.mp hω
  rw [Measure.map_congr he,Measure.map_const,measure_univ,one_smul]
  change Measure.dirac (0 : ℝ) = (Measure.dirac (0 : Field N)).map (fun ω => ω f)
  rw [Measure.map_dirac' (continuous_eval_const f).measurable]
  rfl

theorem fluctuation_limit_zero_iff (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hv : magnetization ν = v) :
    HasFieldLimit atTop (fun R => ν.map (fluctuation v R)) (zeroLaw N) ↔
      ∀ f : SpinTest N, Tendsto (fun R : Scale =>
        ∫ σ, (fluctuation v R σ f)^2 ∂ν.toMeasure) atTop (𝓝 0) := by
  constructor
  · intro hl f
    have ht : Tendsto (fun R => mixedMoment (ν.map (fluctuation v R))
        (fun _ : Fin 2 => f)) atTop (𝓝 0) :=
      (((hasFieldLimit_zeroLaw_iff _ _).mp hl).2 1 (fun _ => f)).2
    simpa only [mixedMoment_fluctuation,Fin.prod_univ_two,sq] using ht
  intro h0
  apply (fluctuation_limit_iff_unique he hβ hv).mpr
  intro R hR ρ hρ
  apply fieldLaw_eq_zero_of_secondMoments
  · intro f
    simpa only [Fin.prod_univ_two,sq] using (hρ.2 2 (fun _ => f)).1
  · intro f
    exact tendsto_nhds_unique (tendsto_fluctuation_sq hρ f) ((h0 f).comp hR)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
