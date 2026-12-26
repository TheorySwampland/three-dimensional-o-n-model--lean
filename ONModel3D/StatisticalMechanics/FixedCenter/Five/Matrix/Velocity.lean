module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Coordinate
import Mathlib.Tactic

/-! Differentiation of the transformed velocity and its squared Jacobian budget. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w d e : ι → ℝ → ℝ}
variable {u : (ι → ℝ) → ι → ℝ} {x : ι → ℝ} {K : ℝ} {H : Matrix ι ι ℝ}

theorem hasFDerivAt_coord (hw : ∀ i, HasDerivAt (w i) (d i (x i)) (x i)) :
    HasFDerivAt (coord w) (lin (diagonal (coord d x))) x := by
  rw [hasFDerivAt_pi']
  intro i
  let p : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h := (hw i).comp_hasFDerivAt (f := fun y : ι → ℝ => y i) x p.hasFDerivAt
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [coord, p, Matrix.mulVec_diagonal]

namespace Chart

variable (h : Chart w d e K)

include h

theorem hasFDerivAt_velocity (hu : HasFDerivAt u (lin H) (coord w x)) :
    HasFDerivAt (velocity w d u)
      (lin (cut (coord d x) (coord e x * u (coord w x)) H)) x := by
  have hw : HasFDerivAt (coord w) (lin (diagonal (coord d x))) x :=
    hasFDerivAt_coord fun i => h.first _ _
  have hd : HasFDerivAt (coord d) (lin (diagonal (coord e x))) x :=
    hasFDerivAt_coord fun i => h.second _ _
  rw [hasFDerivAt_pi']
  intro i
  have hv := (hasFDerivAt_pi'.mp hd i).mul (hasFDerivAt_pi'.mp (hu.comp x hw) i)
  apply hv.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp [cut_mulVec, Matrix.mulVec_diagonal]
  ring

theorem jacobian_velocity (hu : DifferentiableAt ℝ u (coord w x)) :
    jacobian (velocity w d u) x =
      cut (coord d x) (coord e x * u (coord w x)) (jacobian u (coord w x)) := by
  rw [jacobian, (h.hasFDerivAt_velocity (hasFDerivAt_jacobian hu)).fderiv]
  exact LinearMap.toMatrix'_toLin' _

theorem hsSq_velocity_le (hu : DifferentiableAt ℝ u (coord w x)) :
    hsSq (jacobian (velocity w d u) x) ≤
      2 * hsSq (jacobian u (coord w x)) + 2 * K ^ 2 * (∑ i, (u (coord w x) i) ^ 2) := by
  rw [h.jacobian_velocity hu]
  exact hsSq_cut_velocity_le (fun i => h.first_le i (x i)) (fun i => h.second_le i (x i)) _ _

theorem jacobian_velocity_isSymm (hu : DifferentiableAt ℝ u (coord w x))
    (hs : (jacobian u (coord w x)).IsSymm) :
    (jacobian (velocity w d u) x).IsSymm := by
  rw [h.jacobian_velocity hu]
  exact cut_isSymm _ _ hs

end Chart

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
