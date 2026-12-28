module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Bound
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! A common origin for all the signed magnetic probes. A whole
finite sum of probes can be evaluated in one step, before bounding
any of the sensor pairings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory Stress.Fixed
open Selection.Observation.Estimate

abbrev Probe := ℝ × (Fin 3 → Fin 3 → C(SpinConfiguration 2, ℝ))

namespace Probe

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Discrete.Raw} {r : ℕ} {C : ℝ}

private theorem integrable (hU : Construction.Mesh.Local ν U r C) (P : Probe) (i j : Fin 3) :
    Integrable (fun σ => U σ i j * P.2 i j σ) ν.toMeasure :=
  (hU.state i j).1.integrable_mul
    (show MemLp (P.2 i j) 2 ν.toMeasure from
      (P.2 i j).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))

def evaluate (hU : Construction.Mesh.Local ν U r C) : Probe →ₗ[ℝ] ℝ where
  toFun P := P.1 + ∑ i, ∑ j, ∫ σ, U σ i j * P.2 i j σ ∂ν.toMeasure
  map_add' P Q := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ContinuousMap.add_apply, mul_add,
      integral_add (integrable hU P _ _) (integrable hU Q _ _), Finset.sum_add_distrib]
    ring
  map_smul' c P := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      ContinuousMap.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul,
      ← Finset.mul_sum, mul_add]

theorem evaluate_eq (hU : Construction.Mesh.Local ν U r C) (P : Probe) :
    evaluate hU P = P.1 + ∑ i, ∑ j, ∫ σ, U σ i j * P.2 i j σ ∂ν.toMeasure := rfl

def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) (P : Probe) :=
  |P.1| + C * ∑ i, ∑ j, size ν (P.2 i j)

theorem bound (hU : Construction.Mesh.Local ν U r C) (P : Probe) :
    |evaluate hU P| ≤ cost ν C P := by
  rw [evaluate_eq, cost]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have hi : Integrable (fun σ => P.2 i j σ ^ 2) ν.toMeasure :=
    ((P.2 i j).continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact (OrderedPhase.Wick.abs_integral_mul_le_sqrt (hU.state i j).1.integrable_sq hi).trans
    (mul_le_mul_of_nonneg_right (hU.state i j).2 (Real.sqrt_nonneg _))

end Probe
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
