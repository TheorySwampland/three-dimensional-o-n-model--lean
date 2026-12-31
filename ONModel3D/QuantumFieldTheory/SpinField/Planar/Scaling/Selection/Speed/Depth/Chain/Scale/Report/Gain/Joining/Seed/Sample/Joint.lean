module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation
import Mathlib.MeasureTheory.Integral.Prod

/-! Keep the whole spin configuration in a finite private trial.
Its projection is exactly the reference tape used by the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample

open MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (continuous_read)
open UniqueCFT.Report (Law)
open Stress.Fixed.Gap.Report (Test)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

variable {W : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {ν : ProbabilityMeasure Ω} {K : Ω → Law W} {Λ : Finset Site}

def joint (ν : ProbabilityMeasure Ω) (K : Ω → Law W) :=
  (ν.toMeasure.prod Measure.count).withDensity fun x => ENNReal.ofReal ((K x.1).mass x.2)

theorem mean (ν : ProbabilityMeasure Ω) (hk : ∀ w, Measurable (fun σ => (K σ).mass w))
    {f : Ω × W → ℝ} {B : ℝ} (hf : Test f B) :
    (∫ x, f x ∂joint ν K) = ∫ σ, (K σ).mean (fun w => f (σ,w)) ∂ν.toMeasure := by
  have hm : Measurable (fun x : Ω × W => (K x.1).mass x.2) :=
    measurable_from_prod_countable_left hk
  have ht : Test (fun x : Ω × W => (K x.1).mass x.2) 1 :=
    ⟨hm,fun x => by rw [abs_of_pos ((K x.1).positive _)]; exact (K _).le_one _⟩
  have hi : Integrable (fun x : Ω × W => 1*(K x.1).mass x.2 * f x)
      (ν.toMeasure.prod Measure.count) := by
    simp only [one_mul]
    exact (ht.mul hf).integrable _
  have hr := Shield.Raw.integrate_table ν.toMeasure (fun _ => 1) K f hi
  rw [joint,integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal ((K _).positive _).le,smul_eq_mul]
  simpa only [one_mul,mul_one] using hr

theorem probability (ν : ProbabilityMeasure Ω)
    (hk : ∀ w, Measurable (fun σ => (K σ).mass w)) : IsProbabilityMeasure (joint ν K) := by
  have he := mean ν hk (f := fun _ => 1) (B := 1) ⟨measurable_const,fun _ => abs_one.le⟩
  simp only [Law.mean,mul_one,Law.total,integral_const,probReal_univ,smul_eq_mul] at he
  exact ⟨(ENNReal.toReal_eq_one_iff _).mp he⟩

def tape (Λ : Finset Site) (x : Ω × W) := (LayerBridge.Exterior.read Λ x.1,x.2)

omit [Fintype W] [MeasurableSingletonClass W] in
theorem measurable_tape (Λ : Finset Site) : Measurable (tape (W := W) Λ) :=
  ((continuous_read _).measurable.comp measurable_fst).prodMk measurable_snd

theorem projection (hν : IsFreeBoundaryState betaChi ν) {J : Pattern 2 Λ → Law W}
    (hj : ∀ w, Measurable (fun η => (J η).mass w)) :
    (joint ν (J ∘ LayerBridge.Exterior.read Λ)).map (tape Λ) = (Shield.Raw.original ν hj).law := by
  have hk (w) : Measurable fun σ => ((J ∘ LayerBridge.Exterior.read Λ) σ).mass w :=
    (hj w).comp (continuous_read _).measurable
  have := probability ν hk
  change _ = Shield.Raw.trial ν J
  have := Shield.Raw.probability hν hj
  refine Measure.ext fun S hS => (measureReal_eq_measureReal_iff).mp ?_
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Test f 1 := ⟨measurable_const.indicator hS,fun x => by
    by_cases h : x ∈ S <;> simp [f,h]⟩
  have hb : Shield.Frontier.Bounded f := ⟨hf.1,fun x => by
    by_cases h : x ∈ S <;> simp [f,h],fun x => (le_abs_self _).trans (hf.2 x)⟩
  rw [← integral_indicator_one hS,← integral_indicator_one hS]
  change (∫ x, f x ∂(joint ν (J ∘ LayerBridge.Exterior.read Λ)).map (tape Λ)) =
    ∫ x, f x ∂Shield.Raw.trial ν J
  rw [integral_map (measurable_tape Λ).aemeasurable hf.1.aestronglyMeasurable,
    Shield.Raw.mean hν hj hb]
  exact mean ν hk (hf.comp (measurable_tape Λ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Sample
end
