module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Variation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The normalized length parameters are Lipschitz in the observation
variable. The normalization also covers the region near the moving
center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

theorem reciprocal (a b : Point 2) :
    |(depth a)⁻¹ - (depth b)⁻¹| ≤ ‖a-b‖ * (depth a)⁻¹ := by
  have h := Source.Gate.move b (a-b)
  rw [add_comm b,sub_add_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _)))
    (inv_pos.mpr (depth_pos a)).le)

theorem first (a b : Point 2) :
    dist ((depth a)⁻¹ • a) ((depth b)⁻¹ • b) ≤ 2*‖a-b‖ := by
  have h := Source.Gate.direction_dist b (a-b)
  rw [add_comm b,sub_add_cancel] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (div_le_self (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))) zero_le_two)

theorem second (p a b : Point 2) :
    dist ((depth p)⁻¹ • (depth (p+a))⁻¹ • a) ((depth p)⁻¹ • (depth (p+b))⁻¹ • b) ≤
      3*‖a-b‖ := by
  let c := (depth p)⁻¹
  let d := (depth (p+a))⁻¹
  let e := (depth (p+b))⁻¹
  have hc : 0 < c := inv_pos.mpr (depth_pos _)
  have hd : 0 < d := inv_pos.mpr (depth_pos _)
  have he : 0 < e := inv_pos.mpr (depth_pos _)
  have hh : |d-e| ≤ ‖a-b‖*d := by
    simpa only [add_sub_add_left_eq_sub] using reciprocal (p+a) (p+b)
  rw [dist_eq_norm]
  change ‖c • d • a-c • e • b‖ ≤ _
  rw [show c • d • a-c • e • b = (d-e) • c • a + c • e • (a-b) by
    rw [smul_comm (d-e),sub_smul,smul_sub e,smul_sub c,smul_sub c]; abel]
  refine (norm_add_le ..).trans ?_
  have hh' : d * ‖c • a‖ ≤ 2 := by
    rw [← Real.norm_of_nonneg hd.le,← norm_smul,smul_comm d]
    exact Source.Gate.second_norm p a
  rw [norm_smul,Real.norm_eq_abs,norm_smul c (e • _),norm_smul e,
    Real.norm_of_nonneg hc.le,Real.norm_of_nonneg he.le]
  have hv : c * (e*‖a-b‖) ≤ ‖a-b‖ :=
    (mul_le_of_le_one_left (by positivity) (Source.Gate.unit p)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (Source.Gate.unit _))
  linarith only [hv,mul_le_mul_of_nonneg_right hh (norm_nonneg (c • a)),
    mul_le_mul_of_nonneg_left hh' (norm_nonneg (a-b))]

theorem distance (p a b : Point 2) :
    dist (parameters p a 0) (parameters p b 0) ≤ 3*‖a-b‖ := by
  have h₁ := first (p+a) (p+b)
  have h₂ := reciprocal (p+a) (p+b)
  rw [add_sub_add_left_eq_sub] at h₁ h₂
  simp only [parameters,Prod.dist_eq,max_le_iff,Real.dist_eq,zero_mul,sub_self,abs_zero]
  refine ⟨h₁.trans (by linarith only [norm_nonneg (a-b)]),second p a b,?_,by positivity⟩
  linarith only [h₂,mul_le_of_le_one_right (norm_nonneg (a-b)) (Source.Gate.unit (p+a)),
    norm_nonneg (a-b)]

theorem parameter_dist (t : ℝ) (hs : 0 < s) (u A : ℝ) (x y z : Point 2) :
    dist (parameter t s u A x y) (parameter t s u A x z) ≤
      3*ratio t s u x*dist y z := by
  rw [parameter,parameter,Prod.dist_eq,dist_self,max_eq_right dist_nonneg]
  refine (distance _ _ _).trans_eq ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Source.Gate.ratio_pos t hs _ _).le,
    mul_assoc,dist_eq_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
