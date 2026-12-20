module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.MeasureTheory.Integral.Prod

/-! Normalized momentum integrals in ising-ii/random.md, lines 116–148.
Use compact intervals to keep all continuous test integrals finite. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real

abbrev Angle := Set.Icc (-π) π

theorem angle_order : -π ≤ π := neg_le_self pi_pos.le

def circle : Measure Angle :=
  (ENNReal.ofReal (2*π))⁻¹ • (volume.restrict (Set.Ioc (-π) π)).map
    (Set.projIcc _ _ angle_order)

instance circleProbability : IsProbabilityMeasure circle := by
  constructor
  have hp : 0 < 2*π := by positivity
  rw [circle,smul_apply,Measure.map_apply continuous_projIcc.measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,
    sub_neg_eq_add,← two_mul,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem integral_circle {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x : Angle, f x.val ∂circle) = (∫ x in -π..π, f x) / (2*π) := by
  rw [circle,integral_smul_measure,integral_map (f := fun x : Angle => f x.val)
    continuous_projIcc.measurable.aemeasurable
    (hf.comp continuous_subtypeVal).aestronglyMeasurable,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    div_eq_inv_mul, intervalIntegral.integral_of_le angle_order]
  refine congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioc ?_)
  intro x hx
  change f (Set.projIcc (-π) π angle_order x).val = f x
  rw [Set.projIcc_of_mem angle_order (Set.Ioc_subset_Icc_self hx)]

abbrev Cube := (Angle × Angle) × Angle

def grid : Measure Cube := (circle.prod circle).prod circle

instance gridProbability : IsProbabilityMeasure grid := by unfold grid; infer_instance

def symbol (p : Cube) : ℝ :=
  (cos p.1.1.val + cos p.1.2.val + cos p.2.val) / 3

theorem continuous_symbol : Continuous symbol := by
  unfold symbol
  fun_prop

def moment (n : ℕ) : ℝ := ∫ p, symbol p ^ n ∂grid

def lazyMoment (n : ℕ) : ℝ := ∫ p, ((1 + symbol p)/2) ^ n ∂grid

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
