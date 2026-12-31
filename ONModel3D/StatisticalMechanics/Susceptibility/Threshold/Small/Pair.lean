module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Specification
import ONModel3D.StatisticalMechanics.FiniteDLR
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Endpoint.Face

/-! Resample both endpoints in one region. The aligned boundary controls
the absolute value for every exterior. Under the larger free law the
mean loses at most the same product of two aligned magnetizations. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small

open MeasureTheory PhaseDiagram Synchronous Determinant
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
open Dose (arm)

variable {β : ℝ} {D Λ : Finset Site} {u v : Site}

theorem predict_free (β : ℝ) (h : neighborhood D ⊆ Λ) (X : Reading) :
    E (XY.freeLaw β Λ) (predict β D X) = E (XY.freeLaw β Λ) X := by
  rw [E_apply, E_apply, XY.freeLaw, integral_resample_of_interior β h 0 XY.aligned X]
  exact integral_congr_ae (Filter.Eventually.of_forall fun σ => integral_updateLaw β D σ X)

theorem dipole_pair (μ : ProbabilityMeasure (SpinConfiguration 2)) (u v : Site) :
    E μ (dipole (u,v)) = Dose.pair μ u v := by
  simp only [E_apply, dipole_apply, Dose.pair]

theorem dipole_value (hβ : 0 ≤ β) (u v : Site) :
    E (XY.freeState β) (dipole (u,v)) = spinTwoPoint (XY.freeState β) (v-u) :=
  (dipole_pair _ _ _).trans (integral_spin_inner_eq (XY.freeState_stationary hβ) _ _)

theorem predict_upper (hβ : 0 ≤ β) (hu : u ∈ D) (hv : v ∈ D) (σ : SpinConfiguration 2) :
    |predict β D (dipole (u,v)) σ| ≤
      spinTwoPoint (XY.freeState β) (v-u) + arm β D u * arm β D v := by
  let a : ↥D := ⟨u,hu⟩
  let b : ↥D := ⟨v,hv⟩
  refine le_trans ?_ ((Dose.pair_plus_le hβ hu hv).trans
    (add_le_add_left (Dose.pair_free_le hβ hu hv) _))
  change |E (updateLaw β D σ) (dipole (u,v))| ≤ _
  rw [dipole_pair, Dose.pair_charge _ a b, Dose.pair_charge _ a b, readings, integral_updateLaw]
  exact Infrared.Endpoint.charge hβ _ _ _

theorem predict_lower (hβ : 0 ≤ β) (h : neighborhood D ⊆ Λ) (hu : u ∈ D) (hv : v ∈ D) :
    spinTwoPoint (XY.freeState β) (v-u) - arm β D u * arm β D v ≤
      E (XY.freeLaw β Λ) (predict β D (dipole (u,v))) := by
  let a : ↥D := ⟨u,hu⟩
  let b : ↥D := ⟨v,hv⟩
  have hs := (subset_neighborhood D).trans h
  have hg : Dose.pair (XY.freeState β) u v ≤ Dose.pair (XY.plusLaw β D) u v := by
    rw [Dose.pair_charge _ a b, Dose.pair_charge _ a b]
    exact XY.charge_le_plus hβ le_rfl (XY.freeState_gibbs β) (Finset.Subset.refl D) _ 1
  rw [predict_free _ h, dipole_pair, ← dipole_value hβ, dipole_pair, sub_le_iff_le_add]
  refine (hg.trans (Dose.pair_plus_le hβ hu hv)).trans (add_le_add_left ?_ _)
  rw [Dose.pair_charge _ a b, Dose.pair_charge _ a b]
  exact XY.readings_free_le hβ le_rfl (Finset.Subset.refl D) hs _ 1

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Small
