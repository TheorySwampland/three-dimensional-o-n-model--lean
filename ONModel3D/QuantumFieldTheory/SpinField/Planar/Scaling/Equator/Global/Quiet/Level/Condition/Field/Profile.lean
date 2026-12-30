module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Ghost.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Law

/-! The interaction graph as a positive continuous density on
independent lattice spins. The law given by a fixed exterior agrees
with this density for every observation in the volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition

open MeasureTheory StatisticalMechanics
open LayerBridge.Exterior (read continuous_read)
open Equator.Prior.Volume (Config Weight haar reference_eq)
open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open scoped ENNReal

variable {E : Type} [Fintype E] {Λ S : Finset Site} (g : NonGaussian.Bridge.Graph ↥Λ E)

def profile : Weight where
  f σ := density g 1 (read Λ σ) / vacuum g 1
  continuous := ((density_one g).comp (continuous_read _)).div_const _
  pos _ := div_pos (density_pos g 1 _) (vacuum_pos g 1)
  one := by
    have h := integral_map (μ := haar) (continuous_read (N := 2) Λ).measurable.aemeasurable
      (f := density g 1) (density_one g).aestronglyMeasurable
    rw [reference_eq] at h
    rw [integral_div,← h]
    exact (congrArg (· / vacuum g 1) (integral_density g 1)).trans (div_self (vacuum_pos g 1).ne')

theorem profile_depends : DependsOn (profile g).f (Λ : Set Site) :=
  fun _ _ h => congrArg (fun η => density g 1 η / vacuum g 1) (funext fun i => h i.val i.property)

theorem read_fill (Λ : Finset Site) (σ : Config) (η : Pattern 2 Λ) :
    read Λ (fillRegion Λ σ η) = η := by
  funext i
  simp [LayerBridge.Exterior.read,fillRegion]

theorem graphLaw_eq (σ : Config) : (graphLaw g σ).toMeasure =
    ((reference 2 Λ).map (fillRegion Λ σ)).withDensity (fun τ => ENNReal.ofReal ((profile g).f τ)) := by
  have hf := (continuous_fill Λ σ).measurable
  ext s hs
  rw [graphLaw,ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hs,
    withDensity_apply _ hs,setLIntegral_map hs (profile g).continuous.measurable.ennreal_ofReal hf]
  change (LeeYang.prior ↥Λ 2).withDensity (fun η =>
    ENNReal.ofReal (density g 1 η / vacuum g 1)) (fillRegion Λ σ ⁻¹' s) = _
  rw [withDensity_apply _ (hf hs)]
  exact lintegral_congr fun η => by simp only [profile,read_fill]

theorem graph_fits (σ : Config) (h : S ⊆ Λ) : (profile g).Fits (graphLaw g σ) S := by
  intro s hs
  have hf := (continuous_fill Λ σ).measurable
  have hr := (continuous_read (N := 2) S).measurable
  have hb := (continuous_read (N := 2) Λ).measurable
  have hp : read (N := 2) Λ ⁻¹' (fillRegion Λ σ ⁻¹' (read S ⁻¹' s)) = read S ⁻¹' s := by
    ext τ
    have he : read S (fillRegion Λ σ (read Λ τ)) = read S τ :=
      funext fun i => dite_eq_left (h i.property)
    change read S (fillRegion Λ σ (read Λ τ)) ∈ s ↔ _
    rw [he]
    rfl
  have hw := (density_one g).div_const (vacuum g 1)
  have hq (η : Pattern 2 Λ) : 0 < density g 1 η / vacuum g 1 :=
    div_pos (density_pos _ _ _) (vacuum_pos _ _)
  rw [graphLaw,ProbabilityMeasure.toMeasure_map,measureReal_def,Measure.map_apply hf (hr hs)]
  change ((reference 2 Λ).withDensity (fun η => ENNReal.ofReal (density g 1 η / vacuum g 1)) _).toReal = _
  rw [withDensity_apply _ (hf (hr hs)),← ofReal_integral_eq_lintegral_ofReal
    ((hw.integrable_of_hasCompactSupport (.of_compactSpace _)).integrableOn)
    (.of_forall fun η => (hq η).le),ENNReal.toReal_ofReal (integral_nonneg fun η => (hq η).le),
    ← reference_eq,setIntegral_map (hf (hr hs)) hw.aestronglyMeasurable hb.aemeasurable,hp]
  rfl

theorem graph_change {E' : Type} [Fintype E'] (g' : NonGaussian.Bridge.Graph ↥Λ E')
    (σ : Config) {v : Config → ℝ} (hv : Continuous v)
    (he : ∀ τ, (profile g).f τ * Real.exp (v τ) = (profile g').f τ) :
    (graphLaw g' σ).toMeasure = (graphLaw g σ).toMeasure.withDensity
      (fun τ => ENNReal.ofReal (Real.exp (v τ))) := by
  rw [graphLaw_eq,graphLaw_eq,← withDensity_mul _
    (profile g).continuous.measurable.ennreal_ofReal hv.measurable.exp.ennreal_ofReal]
  congr 1
  funext τ
  rw [Pi.mul_apply,← ENNReal.ofReal_mul ((profile g).pos τ).le,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition
end
