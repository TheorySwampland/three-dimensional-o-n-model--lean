module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Harmonic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.LayerChain.Marginal
import all ONModel3D.StatisticalMechanics.FiniteDLR

/-! The actual window channel as a partition integral over the free
sites between two tables. The normalization is independent of the common
rotation of the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Exterior
open scoped InnerProductSpace

variable {C V D : Finset Site}

def normal (β : ℝ) (D : Finset Site) (σ : SpinConfiguration 2) :=
  ∫ η, weight β D (fun x => (σ x).val) η ∂reference 2 D

theorem normal_pos (β : ℝ) (D : Finset Site) (σ : SpinConfiguration 2) :
    0 < normal β D σ := partition_pos _ _ _

theorem normal_rotate (β : ℝ) (D : Finset Site) (σ : SpinConfiguration 2)
    (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) :
    normal β D (rotateConfig U σ) = normal β D σ := by
  have he := (rotatePattern_measurePreserving U D).integral_comp
    (rotatePattern U D).measurableEmbedding (weight β D (U ∘ fun x => (σ x).val))
  simp only [rotate_weight] at he
  exact he.symm

def boltzmann (β : ℝ) (D : Finset Site) : C(SpinConfiguration 2, ℝ) :=
  ⟨fun σ => Real.exp (β * Pressure.energy 2 (incidentBonds D) σ),
    (continuous_const.mul (Pressure.energy _ _).continuous).rexp⟩

theorem boltzmann_fill (β : ℝ) (D : Finset Site) (σ : SpinConfiguration 2) (η : Pattern 2 D) :
    boltzmann β D (fillRegion D σ η) = weight β D (fun x => (σ x).val) η := by
  rw [weight_fill]
  simp only [boltzmann, ContinuousMap.coe_mk, Pressure.energy_apply, bondValue_apply, target]

def fiber (β : ℝ) (C V : Finset Site) (σ : SpinConfiguration 2) (y : Pattern 2 C) :=
  ∫ η, boltzmann β (C ∪ V) (fillRegion V (fillRegion C σ y) η) ∂reference 2 V

theorem continuous_fiber (β : ℝ) (C V : Finset Site) (σ : SpinConfiguration 2) :
    Continuous (fiber β C V σ) := by
  let f (y : Pattern 2 C) (η : Pattern 2 V) :=
    boltzmann β (C ∪ V) (fillRegion V (fillRegion C σ y) η)
  have hc : Continuous f.uncurry :=
    (boltzmann β _).continuous.comp ((continuous_fillRegion V).comp
      (((continuous_fill C σ).comp continuous_fst).prodMk continuous_snd))
  simpa only [Measure.restrict_univ] using!
    continuous_parametric_integral_of_continuous (μ := reference 2 V) hc isCompact_univ

/-- Integrate out only the sites between the observed pattern and the
prescribed exterior. The identity holds even at aligned patterns. -/
theorem marginal (β : ℝ) (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) :
    windowDensity 2 C (β, updateLaw β (C ∪ V) σ) y =
      fiber β C V σ y / normal β (C ∪ V) σ := by
  have hm := (updates_kernel β (Finset.subset_union_left (s₁ := C) (s₂ := V)) σ).window
  have hc : Continuous fun y => fiber β C V σ y / normal β (C ∪ V) σ :=
    (continuous_fiber β C V σ).div_const _
  refine congrFun (LayerChain.eq_of_density_tests (reference 2 C)
    (windowDensity _ _ _).continuous hc ?_) y
  intro F
  let G (ζ : Pattern 2 (C ∪ V)) :=
    observe F (fillRegion (C ∪ V) σ ζ) * weight β (C ∪ V) (fun x => (σ x).val) ζ
  have hi : Integrable G (reference 2 (C ∪ V)) :=
    (((observe F).continuous.comp (continuous_fill _ _)).mul
      (continuous_weight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_windowDensity hm F, integral_updateLaw]
  simp_rw [← mul_div_assoc, integral_div]
  change (∫ ζ, G ζ ∂reference 2 (C ∪ V)) / normal β (C ∪ V) σ = _
  rw [split_integral h hi]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [fiber, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun η => ?_
  have he : read C (fillRegion (C ∪ V) σ (joinPattern h x η)) = x := by
    funext i
    dsimp only [LayerBridge.Exterior.read]
    rw [fillRegion, dite_eq_left (Finset.mem_union_left V i.property)]
    exact join_left h x η i.property _
  change F (read C (fillRegion (C ∪ V) σ (joinPattern h x η))) * _ = _
  rw [he, ← boltzmann_fill, fill_join]

def scale (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) :=
  normal β D σ * windowDensity 2 C (β,μ) y

theorem scale_pos (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) (D C : Finset Site)
    (σ : SpinConfiguration 2) (y : Pattern 2 C) : 0 < scale β μ D C σ y :=
  mul_pos (normal_pos _ _ _) (windowDensity_pos _ _ _)

theorem channel_fiber (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (h : Disjoint C V) (σ : SpinConfiguration 2) (y : Pattern 2 C) (z : Circle) :
    channel β μ (C ∪ V) C (turn z σ) y =
      fiber β C V (turn z σ) y / scale β μ (C ∪ V) C σ y := by
  rw [channel, LayerBridge.Exterior.ratio, marginal β h, turn_rotate, normal_rotate,
    div_div, scale]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Angle
end
