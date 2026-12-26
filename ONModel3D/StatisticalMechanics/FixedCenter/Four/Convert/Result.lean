module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Joint

/-! Integration against the two physical densities. The test can take
values in any real normed space, including the complex numbers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert

open Finset MeasureTheory Four.Stream
open scoped ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ : ℝ}

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

section

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {p : X → Y} {d : Y → ℝ} {F : Y → B}

theorem integral_weight
    (hp : MeasurePreserving p μ (ν.withDensity fun y => ENNReal.ofReal (d y)))
    (hd : Measurable d) (hpos : ∀ y, 0 < d y) (hf : AEStronglyMeasurable F ν) :
    (∫ x, F (p x) ∂μ) = ∫ y, d y • F y ∂ν := by
  have hm := hf.mono_ac (withDensity_absolutelyContinuous ν (fun y => ENNReal.ofReal (d y)))
  rw [← hp.map_eq] at hm
  rw [← integral_map hp.measurable.aemeasurable hm, hp.map_eq,
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _).le]

theorem integrable_weight
    (hp : MeasurePreserving p μ (ν.withDensity fun y => ENNReal.ofReal (d y)))
    (hd : Measurable d) (hpos : ∀ y, 0 < d y) (hf : AEStronglyMeasurable F ν) :
    Integrable (fun x => F (p x)) μ ↔ Integrable (fun y => d y • F y) ν := by
  have hm := hf.mono_ac (withDensity_absolutelyContinuous ν (fun y => ENNReal.ofReal (d y)))
  rw [← hp.map_eq] at hm
  change Integrable (F ∘ p) μ ↔ _
  rw [← integrable_map_measure hm hp.measurable.aemeasurable, hp.map_eq,
    integrable_withDensity_iff_integrable_smul' hd.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hpos _).le]

end

variable [Fintype V] [Fintype E] (G : Graph N V E)

theorem integral_path (hΔ : 0 < Δ) {F : Path N V E m → B}
    (hf : AEStronglyMeasurable F ((Stream.reference N V E).prod volume)) :
    (∫ ω, F (G.path Δ ω) ∂G.law m Δ) =
      ∫ z, G.pathDensity Δ z • F z ∂(Stream.reference N V E).prod volume :=
  integral_weight (path_preserving G m hΔ) (continuous_pathDensity G m Δ).measurable
    (pathDensity_pos G hΔ) hf

theorem integrable_path (hΔ : 0 < Δ) {F : Path N V E m → B}
    (hf : AEStronglyMeasurable F ((Stream.reference N V E).prod volume)) :
    Integrable (fun ω => F (G.path Δ ω)) (G.law m Δ) ↔
      Integrable (fun z => G.pathDensity Δ z • F z) ((Stream.reference N V E).prod volume) :=
  integrable_weight (path_preserving G m hΔ) (continuous_pathDensity G m Δ).measurable
    (pathDensity_pos G hΔ) hf

theorem integral_scatter (hs : 0 < s) {F : Scene N V E → B}
    (hf : AEStronglyMeasurable F ((Stream.reference N V E).prod volume)) :
    (∫ x, F (G.scatter s x) ∂G.snap s) =
      ∫ z, G.sceneDensity s z • F z ∂(Stream.reference N V E).prod volume :=
  integral_weight (scatter_preserving G hs) (continuous_sceneDensity G s).measurable
    (sceneDensity_pos G hs) hf

theorem integrable_scatter (hs : 0 < s) {F : Scene N V E → B}
    (hf : AEStronglyMeasurable F ((Stream.reference N V E).prod volume)) :
    Integrable (fun x => F (G.scatter s x)) (G.snap s) ↔
      Integrable (fun z => G.sceneDensity s z • F z) ((Stream.reference N V E).prod volume) :=
  integrable_weight (scatter_preserving G hs) (continuous_sceneDensity G s).measurable
    (sceneDensity_pos G hs) hf

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert
end
