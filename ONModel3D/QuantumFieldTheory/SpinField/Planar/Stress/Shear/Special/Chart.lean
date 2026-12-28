module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Pairing
import Mathlib.Tactic.Module

/-! A special conformal motion through the origin as a similarity,
one inversion and a translation. The intermediate inversion stays
away from the origin on the central magnetic leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Stress.Geometry Matrix Insertion
open scoped Topology ContDiff

namespace WardFlux
namespace Chart

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {u : Point 2} {j : Fin 3}
    {n : ℕ} {x : Config 2 n}

/-- The denominator of the special motion with parameter t eⱼ. -/
def den (j : Fin 3) (t : ℝ) (v : Point 2) : ℝ :=
  1 - 2 * t * v j + t ^ 2 * radius v ^ 2

def move (j : Fin 3) (t : ℝ) (v : Point 2) : Point 2 :=
  (den j t v)⁻¹ • (v - (t * radius v ^ 2) • axis j)

def normal (j : Fin 3) (t : ℝ) (v : Point 2) : Point 2 :=
  axis j + t • (v - (2 * v j) • axis j)

/-- The product of the local inversion frame and the initial mirror. -/
def rotor (j : Fin 3) (t : ℝ) (v : Point 2) : Tensor :=
  reflection (normal j t v) * reflection (axis j)

def stage (j : Fin 3) (t : ℝ) (v : Point 2) : Point 2 := t • normal j t v

theorem radius_axis (j : Fin 3) : radius (axis (d := 2) j) = 1 := by
  simp [axis, radius, Pi.single_apply]

theorem axis_ne (j : Fin 3) : axis (d := 2) j ≠ 0 := by
  intro he
  have h := radius_axis j
  rw [he] at h
  simp [radius] at h

theorem axis_reflection (j : Fin 3) (v : Point 2) :
    (reflection (axis j)).mulVec v = v - (2 * v j) • axis j := by
  rw [reflection_apply, radius_axis]
  simp [axis]

theorem stage_eq (j : Fin 3) (t : ℝ) (v : Point 2) :
    stage j t v = (t ^ 2) • (reflection (axis j)).mulVec v + t • axis j := by
  rw [stage, normal, axis_reflection]
  module

theorem normal_sq (j : Fin 3) (t : ℝ) (v : Point 2) :
    radius (normal j t v) ^ 2 = den j t v := by
  have he : (axis (d := 2) j) ⬝ᵥ axis j = 1 := by
    rw [← radius_sq, radius_axis, one_pow]
  have hf : v ⬝ᵥ axis j = v j := by simp [axis]
  have hg : axis j ⬝ᵥ v = v j := (dotProduct_comm _ _).trans hf
  simp only [normal, den, radius_sq, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hf, hg]
  ring

theorem stage_sq (j : Fin 3) (t : ℝ) (v : Point 2) :
    radius (stage j t v) ^ 2 = t ^ 2 * den j t v := by
  rw [stage, radius_sq, smul_dotProduct, dotProduct_smul, ← radius_sq, normal_sq,
    smul_eq_mul, smul_eq_mul]
  ring

theorem stage_ne (ht : t ≠ 0) (hu : 0 < den j t u) : stage j t u ≠ 0 := by
  intro he
  have h : 0 < radius (stage j t u) ^ 2 := by rw [stage_sq]; positivity
  rw [he] at h
  simp [radius] at h

theorem move_stage (ht : t ≠ 0) (hu : 0 < den j t u) :
    inversion (stage j t u) + -(t⁻¹ • axis j) = move j t u := by
  rw [inversion, stage_sq, stage, normal, move]
  funext k
  simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  unfold den
  ring

theorem reflection_scale (ht : t ≠ 0) (v : Point 2) :
    reflection (t • v) = reflection v := by
  have he : radius (t • v) ^ 2 = t ^ 2 * radius v ^ 2 := by
    rw [radius_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, radius_sq]
    ring
  rw [reflection, interaction_radius, he, reflection, interaction_radius]
  congr 1
  ext a b
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hv : radius v = 0
  · simp [hv]
  field_simp

theorem rotor_zero (j : Fin 3) (v : Point 2) : rotor j 0 v = 1 := by
  have hr := reflection_orthogonal (axis_ne j)
  rw [reflection_symm] at hr
  simpa only [rotor, normal, zero_smul, add_zero] using hr

theorem den_zero (j : Fin 3) (v : Point 2) : den j 0 v = 1 := by simp [den]
theorem move_zero (j : Fin 3) (v : Point 2) : move j 0 v = v := by simp [move, den_zero]
theorem den_origin (j : Fin 3) (t : ℝ) : den j t 0 = 1 := by simp [den, radius]
theorem move_origin (j : Fin 3) (t : ℝ) : move j t 0 = 0 := by simp [move, radius]

theorem den_deriv (j : Fin 3) (v : Point 2) :
    HasDerivAt (fun t => den j t v) (-2 * v j) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  have he := ((((h.const_mul 2).mul_const (v j)).const_sub 1).add
    ((h.pow 2).mul_const (radius v ^ 2)))
  refine he.congr_deriv ?_
  norm_num

theorem den_eventually (j : Fin 3) (v : Point 2) :
    ∀ᶠ t in 𝓝 0, 0 < den j t v :=
  (den_deriv j v).continuousAt.eventually (lt_mem_nhds (by simp [den_zero]))

end Chart
end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
