module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Pressure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Subgaussian control for every nonnegative input -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {H Hπ : Site → Ω → ℝ} {C D : ℝ} {J V W : Finset Site} {p r : Site → ℝ}

private theorem log_gap {z : ℝ} (hz : 0 ≤ z) :
    z - Real.log (1+z) ≤ z^2 := by
  have hp : 0 < 1+z := by positivity
  calc
    _ ≤ z - (1 - (1+z)⁻¹) := sub_le_sub_left (Real.one_sub_inv_le_log_of_pos hp) _
    _ = (1+z)⁻¹ * z^2 := by field_simp; ring
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hz))

theorem Bounds.exp_le_factor (h : Bounds ν H Hπ C) (hp : ∀ i ∈ V, 0 ≤ p i) (ω : Ω) :
    Real.exp (read H V p ω) ≤
      Real.exp (C^2 * ∑ i ∈ V, p i^2 - ∑ i ∈ V, p i) * factor H ∅ V p ω := by
  have he : factor H ∅ V p ω = Real.exp (∑ i ∈ V, Real.log (1 + p i * H i ω)) := by
    rw [factor, Finset.prod_empty, one_mul, Real.exp_sum]
    exact Finset.prod_congr rfl fun i hi => (Real.exp_log
      (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (hp i hi) (h.bound i ω).1))).symm
  rw [he, ← Real.exp_add, Real.exp_le_exp, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have h₀ := log_gap (mul_nonneg (hp i hi) (h.bound i ω).1)
  rw [mul_pow] at h₀
  have h₁ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.bound i ω).1 (h.bound i ω).2 2) (sq_nonneg (p i))
  linarith only [h₀, h₁]

theorem Bounds.factor_le_exp (h : Bounds ν H Hπ C) (hp : ∀ i ∈ V, 0 ≤ p i) (ω : Ω) :
    factor H ∅ V p ω ≤ Real.exp (∑ i ∈ V, p i) * Real.exp (read H V p ω) := by
  rw [factor, Finset.prod_empty, one_mul, ← Real.exp_add, read, ← Finset.sum_add_distrib,
    Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
    (mul_nonneg (hp i hi) (h.bound i ω).1)) fun i _ => ?_
  rw [show p i + p i * (H i ω - 1) = p i * H i ω by ring, add_comm 1]
  exact Real.add_one_le_exp _

/-- No smallness restriction is imposed on the Laplace parameter. -/
theorem Bounds.exp_read_le [IsProbabilityMeasure ν] (h : Bounds ν H Hπ C)
    (hp : ∀ i ∈ V, 0 ≤ p i) :
    (∫ ω, Real.exp (read H V p ω) ∂ν) ≤
      Real.exp (C^2 * ∑ i ∈ V, p i^2 +
        C^2 * ∑ i ∈ V, ∑ j ∈ V, p i * p j * (1 + ‖i-j‖)⁻¹) := by
  refine (integral_mono ((bounded_exp (h.bounded_read V p)).integrable ν)
    (((h.factor_bounded ∅ V p).const_mul _).integrable ν) (h.exp_le_factor hp)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (h.factor_bound hp) (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← add_assoc, sub_add_cancel]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
