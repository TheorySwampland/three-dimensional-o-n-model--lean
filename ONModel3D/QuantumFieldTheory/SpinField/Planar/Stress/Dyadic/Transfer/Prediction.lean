module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging local free predictions

Take a maximizing wall test only after averaging the net. Then the
same test bounds every summand without choosing signs measurably in
the plan parameter.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {F : Ω → Observable} {r : ℕ} {g : Ω → ℝ}

theorem wallReading_mean_le {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hw : PreservesWall ν r) (hr : 0 < r)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2)
      (μ.prod ν.toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hg : Integrable g μ) (hb : ∀ᵐ ω ∂μ, wallReading ν (F ω) r ≤ g ω) :
    wallReading ν (mean μ F) r ≤ ∫ ω, g ω ∂μ := by
  obtain ⟨d, hd, he⟩ := hw.test hr (mean_measurable hF) hi.integral_prod_right
    (mean_dependsOn hs)
  have hm : Measurable (fun p : Ω × SpinConfiguration 2 => d p.2) :=
    hd.measurable.comp measurable_snd
  have hI : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2 * d p.2)
      (μ.prod ν.toMeasure) :=
    hi.mul_bdd hm.aestronglyMeasurable (c := 1)
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hd.unit _)
  have hswap : (∫ σ, mean μ F σ * d σ ∂ν.toMeasure) =
      ∫ ω, ∫ σ, F ω σ * d σ ∂ν.toMeasure ∂μ := by
    rw [integral_integral_swap (f := fun ω σ => F ω σ * d σ) hI]
    simp_rw [integral_mul_const]
    rfl
  rw [he, hswap]
  refine integral_mono_ae hI.integral_prod_left hg ?_
  filter_upwards [hi.prod_right_ae, hb] with ω hiω hω
  have hf : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  exact (le_abs_self _).trans ((hd.le_reading hw hf hiω).trans hω)

theorem prediction_mean_le (hr : 0 < r)
    (hF : Measurable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2))
    (hi : Integrable (fun p : Ω × SpinConfiguration 2 => F p.1 p.2)
      (μ.prod (freeCube r).toMeasure))
    (hs : ∀ ω, DependsOn (F ω) (box r : Set Site))
    (hg : Integrable g μ) (hb : ∀ᵐ ω ∂μ, prediction (F ω) r ≤ g ω) :
    prediction (mean μ F) r ≤ ∫ ω, g ω ∂μ := by
  have hmean : Measurable (mean μ F) := mean_measurable hF
  rw [prediction_wall hmean]
  apply wallReading_mean_le (wallKernel_preserves hr) hr hF hi hs hg
  filter_upwards [hb] with ω hω
  have hf : Measurable (F ω) := hF.comp (measurable_const.prodMk measurable_id)
  rwa [prediction_wall hf] at hω

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
