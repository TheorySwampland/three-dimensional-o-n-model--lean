module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Secant
public import ONModel3D.StatisticalMechanics.Region
public import ONModel3D.StatisticalMechanics.Specification
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Change of variables under finitely many spin rotations in
center-plane/short.md, lines 46–54. The energy includes exactly
the bonds incident to the region where the spins can change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open MeasureTheory PhaseDiagram PhaseDiagram.Pressure

abbrev Rot (N : ℕ+) := SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

def turn (D : Finset Site) (g : Site → Rot N) (σ : SpinConfiguration N) :
    SpinConfiguration N :=
  fun y => if y ∈ D then rotateSpin (g y) (σ y) else σ y

theorem continuous_turn (D : Finset Site) (g : Site → Rot N) :
    Continuous (turn D g) := by
  apply continuous_pi
  intro y
  by_cases hy : y ∈ D
  · simp only [turn, ite_eq_left hy]
    exact (rotateSpin (g y)).continuous.comp (continuous_apply y)
  · simp only [turn, ite_eq_right hy]
    exact continuous_apply y

theorem turn_inverse (D : Finset Site) (g : Site → Rot N) (σ : SpinConfiguration N) :
    turn D (fun y => (g y).symm) (turn D g σ) = σ := by
  funext y
  by_cases hy : y ∈ D
  · simp only [turn, ite_eq_left hy]
    exact (rotateSpin (g y)).symm_apply_apply _
  · simp only [turn, ite_eq_right hy]

theorem turn_apply_inverse (D : Finset Site) (g : Site → Rot N) (σ : SpinConfiguration N) :
    turn D g (turn D (fun y => (g y).symm) σ) = σ :=
  turn_inverse D (fun y => (g y).symm) σ

def changeWeight (β : ℝ) (D : Finset Site) (g : Site → Rot N) : C(SpinConfiguration N, ℝ) :=
  let E := energy N (incidentBonds D)
  ⟨fun σ => Real.exp (β * (E (turn D g σ) - E σ)),
    (((E.continuous.comp (continuous_turn D g)).sub E.continuous).const_mul β).rexp⟩

theorem changeWeight_apply (β : ℝ) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) :
    changeWeight β D g σ = Real.exp (β * (energy N (incidentBonds D) (turn D g σ) -
      energy N (incidentBonds D) σ)) := rfl

theorem changeWeight_pos (β : ℝ) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) : 0 < changeWeight β D g σ :=
  Real.exp_pos _

theorem integral_update_turn (β : ℝ) (D : Finset Site) (g : Site → Rot N)
    (σ : SpinConfiguration N) (F : C(SpinConfiguration N, ℝ)) :
    (∫ τ, F τ ∂(updateLaw β D σ).toMeasure) =
      ∫ τ, F (turn D g τ) * changeWeight β D g τ ∂(updateLaw β D σ).toMeasure := by
  let U : Pattern N D ≃ₜ Pattern N D := Homeomorph.piCongrRight fun y => rotateSpin (g y.val)
  have hp : MeasurePreserving U (reference N D) (reference N D) :=
    measurePreserving_pi (fun _ : ↥D => sphereLaw N) (fun _ => sphereLaw N)
      (f := fun y => rotateSpin (g y.val)) fun y => rotateSpin_measurePreserving _
  have hu (η : Pattern N D) : fillRegion D σ (U η) = turn D g (fillRegion D σ η) := by
    funext y
    by_cases hy : y ∈ D
    · simp only [fillRegion, turn, ite_eq_left hy, dite_eq_left hy]
      rfl
    · simp only [fillRegion, turn, ite_eq_right hy, dite_eq_right hy]
  let G : C(SpinConfiguration N, ℝ) := F.comp ⟨turn D g, continuous_turn D g⟩ * changeWeight β D g
  change (∫ τ, F τ ∂(updateLaw β D σ).toMeasure) = ∫ τ, G τ ∂(updateLaw β D σ).toMeasure
  rw [integral_updateLaw, integral_updateLaw]
  unfold resample finiteExpectation
  dsimp only
  rw [← hp.integral_comp U.measurableEmbedding
    (fun η => F (fillRegion D σ η) * weight β D (fun x => (σ x).val) η)]
  simp only [G, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    weight_energy, hu, changeWeight_apply, mul_assoc, ← Real.exp_add, mul_sub, sub_add_cancel]

theorem integral_turn (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N)
    (F : C(SpinConfiguration N, ℝ)) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F (turn D g σ) * changeWeight β D g σ ∂μ.toMeasure := by
  have hc : Continuous (fun σ => F (turn D g σ) * changeWeight β D g σ) :=
    (F.continuous.comp (continuous_turn D g)).mul (changeWeight β D g).continuous
  rw [integral_update_of_gibbs hg D
    (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_update_of_gibbs hg D (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (ae_of_all _ fun σ => integral_update_turn β D g σ F)

theorem map_turn_reweight (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N) :
    (reweight μ.toMeasure (changeWeight β D g)).map (turn D g) = μ.toMeasure := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map (continuous_turn D g).aemeasurable F.continuous.aestronglyMeasurable,
    integral_reweight (fun σ => (changeWeight_pos β D g σ).le)]
  exact (integral_turn hg D g F.toContinuousMap).symm

theorem map_turn (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N) :
    μ.toMeasure.map (turn D g) =
      reweight μ.toMeasure (changeWeight β D (fun y => (g y).symm)) := by
  have ht := congrArg (fun ν => Measure.map (turn D g) ν)
    (map_turn_reweight hg D (fun y => (g y).symm)).symm
  simpa only [Measure.map_map (continuous_turn D g).measurable (continuous_turn D _).measurable,
    show turn D g ∘ turn D (fun y => (g y).symm) = id from funext (turn_apply_inverse D g),
    Measure.map_id] using ht

theorem integral_turn_measurable (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N)
    {F : SpinConfiguration N → ℝ} (hF : Measurable F) :
    (∫ σ, F σ ∂μ.toMeasure) = ∫ σ, F (turn D g σ) * changeWeight β D g σ ∂μ.toMeasure := by
  refine Eq.trans ?_ (integral_reweight (μ := μ.toMeasure)
    (fun σ => (changeWeight_pos β D g σ).le) (fun σ => F (turn D g σ)))
  rw [← integral_map (continuous_turn D g).aemeasurable hF.aestronglyMeasurable,
    map_turn_reweight hg]

theorem map_turn_equivalent (hg : IsGibbsState β μ) (D : Finset Site) (g : Site → Rot N) :
    μ.toMeasure.map (turn D g) ≪ μ.toMeasure ∧ μ.toMeasure ≪ μ.toMeasure.map (turn D g) := by
  rw [map_turn hg, reweight]
  exact ⟨withDensity_absolutelyContinuous _ _, withDensity_absolutelyContinuous'
    (changeWeight β D _).continuous.measurable.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun σ => (ENNReal.ofReal_pos.mpr (changeWeight_pos β D _ σ)).ne')⟩

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
end
