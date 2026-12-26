module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Coefficient
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Derivative
public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Stabilizer
import Mathlib.Tactic

/-! The polynomial coefficient space bounds all stabilizer derivatives.
Testing against the second derivative itself eliminates the test vector
without introducing the dimension of the representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Finset
open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d} {i j : Fin N} {n : ℕ}

theorem rot_mem (hi : 0 < i) (hij : i < j) (t : ℝ) :
    Casimir.rot hij.ne t ∈ H N := by
  intro a
  have hj := hi.trans hij
  rw [Casimir.rot_val, plane, Matrix.of_apply]
  by_cases ha : a = 0
  · simp [ha, hi.ne, hj.ne]
  simp [ha, hi.ne, hj.ne]

def rotation (i j : Fin N) (t : ℝ) : H N :=
  if h : 0 < i ∧ i < j then ⟨Casimir.rot h.2.ne t, rot_mem h.1 h.2 t⟩ else 1

theorem rotation_val (hi : 0 < i) (hij : i < j) (t : ℝ) :
    (rotation i j t).val = Casimir.rot hij.ne t := by
  simp [rotation, hi, hij]

theorem second_coefficient (hR : IsType R) (hi : 0 < i) (hij : i < j) (x v : Carrier d) :
    Second (fun t => coefficient hR x v (rotation i j t))
      ⟪x, Casimir.D hR i j (Casimir.D hR i j v)⟫_ℂ := by
  let T := (innerSL ℂ x).restrictScalars ℝ
  simp_rw [coefficient_apply, rotation_val hi hij]
  exact ⟨fun t => T (R (Casimir.rot hij.ne t) (Casimir.D hR i j v)),
    fun t => T.hasFDerivAt.comp_hasDerivAt t (Rotor.right_deriv hR hij.ne v t),
    T.hasFDerivAt.comp_hasDerivAt 0 (Casimir.hasDerivAt_rot hR hij.ne (Casimir.D hR i j v))⟩

theorem rotation_bound (hR : IsType R) (hi : 0 < i) (hij : i < j) {v : Carrier d}
    (hv : v ∈ LinearMap.range (average (kernel N n) R)) :
    ‖Casimir.D hR i j (Casimir.D hR i j v)‖ ≤
      bound (space N n) (rotation i j) * ‖v‖ := by
  let x := Casimir.D hR i j (Casimir.D hR i j v)
  have hc := bound_nonneg (space N n) (rotation i j)
  change ‖x‖ ≤ _
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg hc (norm_nonneg _)
  have he : ‖⟪x,x⟫_ℂ‖ ≤ bound (space N n) (rotation i j) * (‖x‖ * ‖v‖) :=
    (second_le _ _ (coefficient_mem hR x hv) (second_coefficient hR hi hij x v)).trans
      (mul_le_mul_of_nonneg_left (coefficient_le hR x v) hc)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, sq,
    mul_left_comm (bound _ _)] at he
  exact le_of_mul_le_mul_left he (norm_pos_iff.mpr hx)

def constant (N : ℕ+) (n : ℕ) :=
  ∑ i ∈ Ioi (0 : Fin N), ∑ j ∈ Ioi i, bound (space N n) (rotation i j)

theorem constant_nonneg (N : ℕ+) (n : ℕ) : 0 ≤ constant N n :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => bound_nonneg _ _

theorem stable (hR : IsType R) {v : Carrier d}
    (hv : v ∈ LinearMap.range (average (kernel N n) R)) : Rotor.Stable hR (constant N n) v := by
  unfold Rotor.Stable constant
  simp_rw [sum_mul]
  exact sum_le_sum fun _ hi => sum_le_sum fun _ hj =>
    rotation_bound hR (mem_Ioi.mp hi) (mem_Ioi.mp hj) hv

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
