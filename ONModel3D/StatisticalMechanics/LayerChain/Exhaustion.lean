module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.Convergence

/-! Uniform conditional expectations along an exhaustion, center-plane/short.md,
lines 26–30. The tower property and L¹ contraction bound the error at
every intermediate σ-algebra by twice the error at the lower endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open MeasureTheory Filter
open scoped Topology

theorem eventually_condExp_close {X : Type*} [m₀ : MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace X} {F : X → ℝ}
    (hmono : Monotone m) (hle : ∀ n, m n ≤ m₀) (_hF : Integrable F μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U : MeasurableSpace X, m n ≤ U → U ≤ ⨆ n, m n →
      (∫ x, |(μ[F | U]) x - (μ[F | ⨆ n, m n]) x| ∂μ) ≤ ε := by
  let ℱ : Filtration ℕ m₀ := ⟨m, hmono, hle⟩
  let M := ⨆ n, m n
  have hM : M ≤ m₀ := iSup_le hle
  have ht : Tendsto (fun n => eLpNorm (μ[F | m n] - μ[F | M]) 1 μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ) F
  have hi (U : MeasurableSpace X) : Integrable (μ[F | U]) μ := integrable_condExp
  have hreal : Tendsto (fun n => ∫ x, |(μ[F | m n]) x - (μ[F | M]) x| ∂μ)
      atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal (x := 0) (by simp)).tendsto.comp ht
    rw [ENNReal.toReal_zero] at h
    refine h.congr fun n => ?_
    have hmeas := ((hi (m n)).sub (hi M)).aestronglyMeasurable
    rw [Function.comp_apply, eLpNorm_one_eq_lintegral_eNorm hmeas,
      ← integral_norm_eq_lintegral_eNorm hmeas]
    simp only [Pi.sub_apply, Real.norm_eq_abs]
  filter_upwards [hreal.eventually_lt_const (half_pos hε)] with n hn
  intro U hnU hUM
  have hsub := condExp_sub (hi (m n)) (hi M) U
  have hid : μ[μ[F | m n] | U] = μ[F | m n] :=
    condExp_of_stronglyMeasurable (hUM.trans hM)
      (stronglyMeasurable_condExp.mono hnU) (hi (m n))
  rw [hid] at hsub
  have hu := condExp_condExp_of_le (μ := μ) (f := F) hUM hM
  have hlo : (∫ x, |(μ[F | U]) x - (μ[F | m n]) x| ∂μ) ≤
      ∫ x, |(μ[F | m n]) x - (μ[F | M]) x| ∂μ := by
    have h := integral_norm_condExp_le (μ := μ) (m := U) (μ[F | m n] - μ[F | M])
    simp only [Real.norm_eq_abs, Pi.sub_apply] at h
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h
    filter_upwards [hsub, hu] with x hx hx'
    rw [hx, Pi.sub_apply, hx', abs_sub_comm]
  have hij (U V : MeasurableSpace X) :
      Integrable (fun x => |(μ[F | U]) x - (μ[F | V]) x|) μ := ((hi U).sub (hi V)).abs
  calc
    _ ≤ ∫ x, |(μ[F | U]) x - (μ[F | m n]) x| + |(μ[F | m n]) x - (μ[F | M]) x| ∂μ :=
      integral_mono (hij U M) ((hij U (m n)).add (hij (m n) M))
        (fun x => abs_sub_le _ ((μ[F | m n]) x) _)
    _ ≤ ε := by
      rw [integral_add (hij U (m n)) (hij (m n) M)]
      exact (add_le_add (hlo.trans hn.le) hn.le).trans_eq (add_halves ε)

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
