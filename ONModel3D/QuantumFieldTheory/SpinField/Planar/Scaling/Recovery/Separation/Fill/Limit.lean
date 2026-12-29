module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Fill.Limit.Square
import Mathlib.Probability.Martingale.Convergence

/-! Convergence of magnetic predictions through an increasing family of
subregions. Generation is only required modulo null sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill.Limit

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type} {w : MeasurableSpace Ω} [m : MeasurableSpace Ω]

theorem converges (μ : Measure Ω) [IsProbabilityMeasure μ]
    {u : ℕ → MeasurableSpace Ω} (hm : Monotone u)
    (hw : w ≤ m) (hu : ∀ n, u n ≤ w)
    (he : ∀ F : Ω → ℝ, Measurable[w] F →
      ∃ G, Measurable[⨆ n, u n] G ∧ F =ᵐ[μ] G)
    {F : Ω → ℝ} (hF : MemLp F 2 μ) :
    Tendsto (fun n => ∫ ω, ((μ[F | w]) ω - (μ[F | u n]) ω)^2 ∂μ) atTop (𝓝 0) := by
  have hl (n) := (hu n).trans hw
  let ℱ : Filtration ℕ m := ⟨u,hm,hl⟩
  obtain ⟨G,hg,hg'⟩ := he (μ[F | w]) stronglyMeasurable_condExp.measurable
  have hi : Integrable G μ := integrable_condExp.congr hg'
  have ht := condExp_condExp_of_le (μ := μ) (f := F) (iSup_le hu) hw
  have hs := (ht.symm.trans (condExp_congr_ae (m := ⨆ n, u n) hg'))
  rw [condExp_of_stronglyMeasurable (iSup_le hl) hg.stronglyMeasurable hi] at hs
  refine square hl hF (hF.condExp one_le_two) ?_
  filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := ℱ) F,hs.trans hg'.symm] with x hx hx'
  rw [← hx']
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Fill.Limit
