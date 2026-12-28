module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
public import ONModel3D.StatisticalMechanics.GibbsLimit

/-!
# Relative entropy of nested conditional laws

Revealing fewer exterior spins increases the conditional entropy.
The difference is the mean relative entropy of two finite marginals.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read information)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B U V : Finset Site}

theorem E_move (hν : IsFreeBoundaryState betaChi ν) (a : Site) (U : Finset Site) :
    E ν (move a U) = E ν U := by
  have he := integral_translate a ν (continuous_log_density U)
  rw [(translationInvariant_iff ν).mp (Threshold.state_of_free hν).stationary a] at he
  simp only [E, density_move, ← he]

def reading (U B : Finset Site) (σ : SpinConfiguration 2) :=
  Real.log (windowDensity 2 B (betaChi, updateLaw betaChi U σ) (read B σ))

theorem continuous_reading (U B : Finset Site) : Continuous (reading U B) :=
  (((windowDensity 2 B).continuous.comp
    (continuous_const.prodMk (continuous_updateLaw 2 betaChi U))).eval
      (LayerBridge.Exterior.continuous_read B)).log fun _ => (windowDensity_pos _ _ _).ne'

theorem increment (ν : ProbabilityMeasure (SpinConfiguration 2)) (h : B ⊆ U) :
    E ν (U \ B) - E ν U = ∫ σ, reading U B σ ∂ν.toMeasure := by
  rw [E, E, neg_sub_neg]
  rw [← integral_sub
    ((continuous_log_density U).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_log_density _).integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (.of_forall fun σ => by
    dsimp only [reading]
    rw [← density_ratio h, Real.log_div (density_pos _ _).ne' (density_pos _ _).ne'])

private theorem update_reading (h : U ⊆ V) (σ : SpinConfiguration 2) (B : Finset Site) :
    (∫ τ, reading V B τ ∂(updateLaw betaChi U σ).toMeasure) =
      ∫ τ, Real.log (windowDensity 2 B (betaChi, updateLaw betaChi V σ) (read B τ))
          ∂(updateLaw betaChi U σ).toMeasure := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨_, continuous_reading V B⟩
  let G : C(SpinConfiguration 2, ℝ) :=
    ⟨_, ((windowDensity 2 B (betaChi, updateLaw betaChi V σ)).continuous.log
      (fun _ => (windowDensity_pos _ _ _).ne')).comp (LayerBridge.Exterior.continuous_read B)⟩
  change (∫ τ, F τ ∂(updateLaw betaChi U σ).toMeasure) =
    ∫ τ, G τ ∂(updateLaw betaChi U σ).toMeasure
  rw [integral_updateLaw, integral_updateLaw]
  simp only [resample, finiteExpectation, F, G, ContinuousMap.coe_mk, reading,
    Function.comp_apply, update_fill h]

/-- Mean relative entropy of the laws of the spins in B after updating
U or the larger region V. For nested sets this is the information
between B and V ∖ U conditioned on all spins outside V. -/
def price (ν : ProbabilityMeasure (SpinConfiguration 2)) (B U V : Finset Site) : ℝ :=
  ∫ σ, Lateral.entropy betaChi B (updateLaw betaChi U σ)
    (updateLaw betaChi V σ) ∂ν.toMeasure

theorem price_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hb : B ⊆ U) (h : U ⊆ V) : 0 ≤ price ν B U V :=
  integral_nonneg fun σ =>
    Lateral.entropy_nonneg (LayerBridge.Exterior.updates_kernel betaChi hb σ).window
      (LayerBridge.Exterior.updates_kernel betaChi (hb.trans h) σ).window

theorem price_eq (hν : IsFreeBoundaryState betaChi ν) (hb : B ⊆ U) (h : U ⊆ V) :
    price ν B U V = (E ν V - E ν (V \ B)) - (E ν U - E ν (U \ B)) := by
  have hu := LayerBridge.Surface.inRegion_of_gibbs (free_isGibbs hν) U U (Finset.Subset.refl U)
  have hi (D : Finset Site) : Integrable (reading D B) ν.toMeasure :=
    (continuous_reading D B).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [show (E ν V - E ν (V \ B)) - (E ν U - E ν (U \ B)) =
    (E ν (U \ B) - E ν U) - (E ν (V \ B) - E ν V) by ring,
    increment ν hb, increment ν (hb.trans h), hu.integral (hi U), hu.integral (hi V),
    ← integral_sub (hu.integrable (hi U)) (hu.integrable (hi V))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [update_reading h, update_reading (Finset.Subset.refl U)]
  exact Lateral.entropy_eq_sub ..

/-- The increment for removing B from U increases if the unrevealed
region is enlarged to V. -/
theorem increment_mono (hν : IsFreeBoundaryState betaChi ν) (hb : B ⊆ U) (h : U ⊆ V) :
    E ν U - E ν (U \ B) ≤ E ν V - E ν (V \ B) := by
  rw [← sub_nonneg, ← price_eq hν hb h]
  exact price_nonneg ν hb h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
