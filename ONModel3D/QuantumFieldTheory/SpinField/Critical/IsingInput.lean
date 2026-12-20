module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.WickBound
import ONModel3D.StatisticalMechanics.Ising.Critical
import ONModel3D.StatisticalMechanics.Ising.Free
import ONModel3D.StatisticalMechanics.PhaseDiagram.Conditioning
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import NonzeroQFT.CurrentStep
import NonzeroQFT.WickGrowth

/-! Ising inputs for the common vector construction at the bulk threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram StatisticalMechanics.Ising
open ConstructiveQFT.Model.Ising3D.ScalingLimit (spinValue hasFreeBoxWickBound)

namespace OneComponent

variable {ν : ProbabilityMeasure (SpinConfiguration 1)}

private theorem continuous_sign (x : Site) :
    Continuous fun σ : Site → Bool => spinValue σ x :=
  (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else -1)).comp
    (continuous_apply x)

private theorem decode (σ : SpinConfiguration 1) (x : Site) (i : Fin (1 : ℕ+)) :
    spinValue (configEquiv.symm σ) x = (σ x).val i := by
  rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0]
  exact coordinate_decode σ x

theorem positive (hf : IsFreeBoundaryState (criticalBeta 1) ν) : HasPositiveSpinMoments ν := by
  intro n l z
  have hb : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState (criticalBeta 1)
      (lawEquiv ν) := boolean_of_free hf
  have h := hb.integral_prod_spinValue_nonneg criticalBeta_one_pos.le z
  have hc : Continuous fun σ : Site → Bool => ∏ j, spinValue σ (z j) :=
    continuous_finsetProd _ fun j _ => continuous_sign (z j)
  rw [integral_lawEquiv ν hc] at h
  have he (σ : SpinConfiguration 1) : (∏ j, spinValue (configEquiv.symm σ) (z j)) =
      ∏ j, (σ (z j)).val (l j) := Finset.prod_congr rfl fun j _ => decode σ (z j) (l j)
  simp only [he] at h
  exact h

private theorem integral_power (ν : ProbabilityMeasure (SpinConfiguration 1))
    (i : Fin (1 : ℕ+)) (S : Finset Site) (c : Site → ℝ) (m : ℕ) :
    (∫ σ, (∑ x ∈ S, c x * spinValue σ x)^m ∂(lawEquiv ν).toMeasure) =
      ∫ σ, (weightedSpin S c σ i)^m ∂ν.toMeasure := by
  have hc : Continuous fun σ : Site → Bool => (∑ x ∈ S, c x * spinValue σ x)^m :=
    (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_sign x)).pow m
  rw [integral_lawEquiv ν hc]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [weightedSpin_apply]
  exact congrArg (fun r : ℝ => r^m)
    (Finset.sum_congr rfl fun x _ => congrArg (c x * ·) (decode σ x i))

/-- The underlying Ising bound is for nonnegative coefficients. Joint
Griffiths positivity and the cosh series supply the signed pressure bound. -/
theorem pressure (hν : IsCriticalSpinState ν) (hf : IsFreeBoundaryState (criticalBeta 1) ν) :
    HasComponentPressure ν := by
  have hb : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState (criticalBeta 1)
      (lawEquiv ν) := boolean_of_free hf
  have hw := (hasFreeBoxWickBound criticalBeta_one_pos.le).hasSpinWickBound hb
  refine componentPressure_of_wick hν (positive hf) fun i S c hc k => ?_
  rw [← integral_power ν i S c, ← integral_power ν i S c]
  exact hw.integral_finset_spin_pow_le S c hc k

/-- All four probabilistic inputs refer to the same stationary critical
law. The uniqueness theorem is applied only in spin dimension one. -/
theorem exists_state :
    ∃ ν : ProbabilityMeasure (SpinConfiguration 1),
      IsCriticalSpinState ν ∧ IsFreeBoundaryState (criticalBeta 1) ν ∧
      HasPositiveSpinMoments ν ∧ HasComponentPressure ν := by
  obtain ⟨ν,ht,hu⟩ := exists_unique_critical_gibbs_state_one
  have hg := (hu ν.val).mpr rfl
  have hν : IsCriticalSpinState ν.val := by
    refine ⟨criticalBeta_one_pos, ht, hg, pure_of_unique hg critical_gibbs_unique, fun U => ?_⟩
    exact ⟨(continuous_pi fun x => (continuous_rotatePoint U).comp (continuous_apply x)).measurable,
      congrArg ProbabilityMeasure.toMeasure (rotate_free U ν.property)⟩
  exact ⟨ν.val,hν,ν.property,positive ν.property,pressure hν ν.property⟩

end OneComponent
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
