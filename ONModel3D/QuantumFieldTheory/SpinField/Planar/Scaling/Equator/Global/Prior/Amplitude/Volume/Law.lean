module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition

/-! # Entropy and score from an explicit marginal density

If the law of the spins on a finite set agrees with a positive
continuous weight, its relative entropy and its logarithmic density are
read directly from the averaged weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open InformationTheory StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

theorem reference_eq (S : Finset Site) : haar.map (read S) = reference 2 S :=
  Measure.infinitePi_map_restrict (fun _ : Site => sphereLaw 2)

namespace Weight

variable (w : Weight) {S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The marginal density as a function of the spins on `S` only. -/
def table (S : Finset Site) (η : Pattern 2 S) : ℝ :=
  w.dens S (fillRegion S PhaseDiagram.XY.aligned η)

theorem table_read (S : Finset Site) (σ : Config) : w.table S (read S σ) = w.dens S σ :=
  w.dens_depends S fun x hx => by
    simp only [fillRegion,dite_eq_left (show x ∈ S from hx)]
    rfl

theorem continuous_table (S : Finset Site) : Continuous (w.table S) :=
  (w.continuous_dens S).comp (continuous_fill S _)

theorem table_pos (S : Finset Site) (η : Pattern 2 S) : 0 < w.table S η := w.dens_pos _ _

/-- The law `ν` has weight `w` for all events on `S`. -/
def Fits (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Finset Site) : Prop :=
  ∀ E : Set (Pattern 2 S), MeasurableSet E →
    ν.toMeasure.real (read S ⁻¹' E) = ∫ σ in read S ⁻¹' E, w.f σ ∂haar

variable {w} (h : w.Fits ν S)

include h in
theorem Fits.marginal : ν.toMeasure.map (read S) =
    (reference 2 S).withDensity (fun η => ENNReal.ofReal (w.table S η)) := by
  have hm := (continuous_read (N := 2) S).measurable
  ext E hE
  rw [Measure.map_apply hm hE,withDensity_apply _ hE,← reference_eq,
    setLIntegral_map hE (w.continuous_table S).measurable.ennreal_ofReal hm]
  simp only [table_read]
  have hi := (integrable (w.continuous_dens S) haar).integrableOn (s := read S ⁻¹' E)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun σ => (w.dens_pos S σ).le),
    ← ofReal_measureReal]
  refine congrArg ENNReal.ofReal ((h E hE).trans ?_)
  have he := hm hE
  have hg : DependsOn ((read S ⁻¹' E).indicator fun _ => (1:ℝ)) (S : Set Site) := by
    intro σ τ hs
    have hh : read S σ = read S τ := funext fun i => hs i.val i.property
    by_cases hx : σ ∈ read S ⁻¹' E
    · have hy : τ ∈ read S ⁻¹' E := by
        change read S τ ∈ E
        rw [← hh]
        exact hx
      rw [Set.indicator_of_mem hx,Set.indicator_of_mem hy]
    have hy : τ ∉ read S ⁻¹' E := fun hy => hx (by
      change read S σ ∈ E
      rw [hh]
      exact hy)
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hy]
  have hp (f : Config → ℝ) : (fun σ => f σ * (read S ⁻¹' E).indicator (fun _ => (1:ℝ)) σ) =
      (read S ⁻¹' E).indicator f := by
    funext σ
    by_cases hx : σ ∈ read S ⁻¹' E
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,mul_one]
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,mul_zero]
  have hh := integral_mean_mul_of (f := w.f) (g := (read S ⁻¹' E).indicator fun _ => (1:ℝ))
    (by rw [hp]; exact (integrable w.continuous haar).indicator he) hg
  rw [hp (mean S w.f),hp w.f,integral_indicator he,integral_indicator he] at hh
  exact hh.symm

include h in
theorem Fits.score : ∀ᵐ σ ∂ν.toMeasure, score ν S σ = Real.log (w.dens S σ) := by
  have hm := (continuous_read (N := 2) S).measurable
  have hr : (ν.toMeasure.map (read S)).rnDeriv (reference 2 S) =ᵐ[reference 2 S]
      fun η => ENNReal.ofReal (w.table S η) := by
    rw [h.marginal]
    exact Measure.rnDeriv_withDensity _ (w.continuous_table S).measurable.ennreal_ofReal
  have ha : ν.toMeasure.map (read S) ≪ reference 2 S :=
    h.marginal ▸ withDensity_absolutelyContinuous _ _
  filter_upwards [ae_of_ae_map hm.aemeasurable (ha.ae_eq hr)] with σ hσ
  rw [Prior.score,llr,hσ,ENNReal.toReal_ofReal (w.table_pos S _).le,table_read]

include h in
theorem Fits.integral {F : Config → ℝ} (hf : Continuous F) (hd : DependsOn F (S : Set Site)) :
    (∫ σ, F σ ∂ν.toMeasure) = w.expect F := by
  let G : Pattern 2 S → ℝ := fun η => F (fillRegion S PhaseDiagram.XY.aligned η)
  have hc : Continuous G := hf.comp (continuous_fill S _)
  have hm := (continuous_read (N := 2) S).measurable
  have hg (σ : Config) : G (read S σ) = F σ := hd fun x hx => by
    simp only [fillRegion,dite_eq_left (show x ∈ S from hx)]
    rfl
  rw [w.expect_mean hf hd]
  have h₁ := integral_map (μ := ν.toMeasure) hm.aemeasurable (f := G) hc.aestronglyMeasurable
  have h₂ := integral_map (μ := haar) hm.aemeasurable (f := fun η => w.table S η * G η)
    ((w.continuous_table S).mul hc).aestronglyMeasurable
  simp only [hg,table_read] at h₁ h₂
  rw [← h₁,h.marginal,integral_withDensity_eq_integral_toReal_smul
    (w.continuous_table S).measurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w.table_pos S _).le,smul_eq_mul]
  rw [← reference_eq,h₂]
  exact integral_congr_ae (.of_forall fun σ => mul_comm _ _)

include h in
theorem Fits.entropy : Prior.entropy ν S = -w.expect fun σ => Real.log (w.dens S σ) := by
  have hm := (continuous_read (N := 2) S).measurable
  have hp : IsProbabilityMeasure (ν.toMeasure.map (read S)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hc := (w.continuous_table S).log fun η => (w.table_pos S η).ne'
  have ha : ν.toMeasure.map (read S) ≪ reference 2 S :=
    h.marginal ▸ withDensity_absolutelyContinuous _ _
  have hd : DependsOn (fun σ => Real.log (w.dens S σ)) (S : Set Site) :=
    fun σ τ he => congrArg Real.log (w.dens_depends S he)
  rw [Prior.entropy,toReal_klDiv_of_measure_eq ha (by simp),← h.integral (w.continuous_log S) hd]
  have hs := h.score
  have hi := integral_map (μ := ν.toMeasure) hm.aemeasurable
    (f := llr (ν.toMeasure.map (read S)) (reference 2 S))
    (measurable_llr _ _).aestronglyMeasurable
  rw [hi]
  exact congrArg Neg.neg (integral_congr_ae hs)

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
