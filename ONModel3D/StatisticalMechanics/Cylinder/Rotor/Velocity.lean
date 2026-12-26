module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Operator

/-! The scaled coordinate generators and their rotation curves.
All analytic estimates below use the operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

variable {i j : Fin N} {K t : ℝ}

theorem op_mul_smul (A B : Op d) (z : ℝ) : A * (z • B) = z • (A * B) :=
  A.comp_smul z B

theorem op_smul_mul (A B : Op d) (z : ℝ) : (z • A) * B = z • (A * B) := rfl

def Y (hR : IsType R) (L : ℕ+) (i j : Fin N) : Op d :=
  (Real.sqrt L.val)⁻¹ • LinearMap.toContinuousLinearMap (Casimir.D hR i j)

theorem Y_apply (hR : IsType R) (L : ℕ+) (i j : Fin N) (x : Carrier d) :
    Y hR L i j x = (Real.sqrt L.val)⁻¹ • Casimir.D hR i j x := rfl

theorem width_pos (L : ℕ+) : 0 < (L.val:ℝ) := Nat.cast_pos.mpr L.pos

theorem sqrt_pos (L : ℕ+) : 0 < Real.sqrt L.val := Real.sqrt_pos.mpr (width_pos L)

theorem Y_norm (hR : IsType R) (hc : HasCasimir R c) (hK : 0 ≤ K)
    (hb : c ≤ K^2 * L.val) (i j : Fin N) : ‖Y hR L i j‖ ≤ K := by
  refine ContinuousLinearMap.opNorm_le_bound _ hK fun x => ?_
  rw [Y_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sqrt_pos L)),
    inv_mul_le_iff₀ (sqrt_pos L)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (width_pos L).le, mul_pow]
  refine (Casimir.norm_sq_le hR hc _ _ _).trans ?_
  rw [mul_left_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)

theorem act_deriv_zero (hR : IsType R) (h : i ≠ j) :
    HasDerivAt (fun t => act R (Casimir.rot h t))
      (LinearMap.toContinuousLinearMap (Casimir.D hR i j)) 0 :=
  derivative fun x => Casimir.hasDerivAt_rot hR h x

theorem act_deriv (hR : IsType R) (h : i ≠ j) (s : ℝ) :
    HasDerivAt (fun t => act R (Casimir.rot h t))
      (act R (Casimir.rot h s) * LinearMap.toContinuousLinearMap (Casimir.D hR i j)) s := by
  have hh := (act_deriv_zero hR h).scomp_of_eq s ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  rw [one_smul] at hh
  refine (hh.const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, ← act_mul, ← Casimir.rot_add, add_sub_cancel]

def wave (R : Action N d) (L : ℕ+) (i : Axis N) (x : ℝ) : Op d :=
  act R (Casimir.rot i.property.ne (x / Real.sqrt L.val))

theorem continuous_wave (hR : IsType R) (L : ℕ+) (i : Axis N) : Continuous (wave R L i) :=
  (continuous_act hR).comp ((Casimir.continuous_rot _).comp (continuous_id.div_const _))

theorem wave_zero (R : Action N d) (L : ℕ+) (i : Axis N) : wave R L i 0 = 1 := by
  rw [wave, zero_div, Casimir.rot_zero, act_one]

theorem wave_norm (hR : IsType R) (L : ℕ+) (i : Axis N) (x : ℝ) : ‖wave R L i x‖ ≤ 1 :=
  act_norm hR _

theorem wave_deriv (hR : IsType R) (L : ℕ+) (i : Axis N) (x : ℝ) :
    HasDerivAt (wave R L i) (wave R L i x * Y hR L 0 i) x := by
  have hd := (act_deriv hR i.property.ne _).scomp x
    ((hasDerivAt_id' x).div_const (Real.sqrt L.val))
  rw [one_div] at hd
  rw [Y, op_mul_smul]
  exact hd

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
