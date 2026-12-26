module

public import ONModel3D.StatisticalMechanics.Cylinder.Mehler.Affinity
import Mathlib.Tactic

/-! The normalized periodic pair and the mass of the geometric mean of two opposite-layer laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler

open Finset Filter MeasureTheory ProbabilityTheory FixedCenter
open scoped Topology Matrix NNReal Real

variable {I : Type} [Fintype I] {u v t : ℝ}

theorem mixed_trace (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (I : Type) [Fintype I] :
    (∫ p, D u p.1 p.2 * D v p.1 p.2 ∂(ν I).prod (ν I)) = trace I (u * v) := by
  classical
  have hi : Integrable (fun p => D u p.1 p.2 * D v p.1 p.2) ((ν I).prod (ν I)) := by
    simpa only [Matrix.one_mulVec] using
      integrable_overlap hu hv (Q := (1 : Matrix I I ℝ)) (by simp)
  rw [integral_prod _ hi]
  simp only [compose hu hv, diagonal (mul_mem hu hv)]

theorem integral_joint (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ p, joint u v p ∂(ν I).prod (ν I)) = 1 := by
  unfold joint
  rw [integral_div, mixed_trace hu hv, div_self (trace_pos I (mul_mem hu hv)).ne']

theorem law_probability (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) : IsProbabilityMeasure (law I u v) := by
  constructor
  have hi := integrable_pos (integral_joint I hu hv) one_pos
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun p => (joint_pos hu hv p).le),
    integral_joint I hu hv, ENNReal.ofReal_one]

theorem integral_law (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (f : (I → ℝ) × (I → ℝ) → ℝ) :
    (∫ p, f p ∂law I u v) = ∫ p, joint u v p * f p ∂(ν I).prod (ν I) := by
  rw [law, integral_withDensity_eq_integral_toReal_smul
    (continuous_joint u v).measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (joint_pos hu hv _).le, smul_eq_mul]

theorem square (hu : u ∈ Set.Ioo (0 : ℝ) 1) (p : (I → ℝ) × (I → ℝ)) :
    U u p.1 p.2 ^ 2 = joint u u p := by
  rw [U, div_pow, Real.sq_sqrt (trace_pos I (sq_mem hu)).le, joint, sq, sq]

theorem integral_square (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ p, U u p.1 p.2 ^ 2 ∂(ν I).prod (ν I)) = 1 := by
  simp only [square hu, integral_joint I hu hu]

theorem geometric (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (p : (I → ℝ) × (I → ℝ)) :
    U u p.1 p.2 * U v p.1 p.2 =
      trace I (u * v) / (√(trace I (u ^ 2)) * √(trace I (v ^ 2))) * joint u v p := by
  rw [U, U, div_mul_div_comm, joint, div_mul_div_comm, mul_comm (trace I (u * v)),
    mul_div_mul_right _ _ (trace_pos I (mul_mem hu hv)).ne']

theorem geometric_sqrt (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hv : v ∈ Set.Ioo (0 : ℝ) 1)
    (p : (I → ℝ) × (I → ℝ)) :
    √(joint u u p * joint v v p) =
      trace I (u * v) / (√(trace I (u ^ 2)) * √(trace I (v ^ 2))) * joint u v p := by
  rw [← square hu, ← square hv, ← mul_pow,
    Real.sqrt_sq (mul_pos (U_pos hu _ _) (U_pos hv _ _)).le, geometric hu hv]

theorem mixed_mass (I : Type) [Fintype I] (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ p, √(joint u u p * joint v v p) ∂(ν I).prod (ν I)) =
      trace I (u * v) / (√(trace I (u ^ 2)) * √(trace I (v ^ 2))) := by
  simp only [geometric_sqrt hu hv]
  rw [integral_const_mul, integral_joint I hu hv, mul_one]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mehler
end
