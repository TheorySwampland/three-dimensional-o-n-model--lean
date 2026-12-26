module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Test

/-! The integrated ratio of the temporal test to the one-step symbol is exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

theorem jump_double (t : ℝ) : jump (2*t) = 4 * Real.sin t ^2 := by
  unfold jump
  rw [Real.cos_two_mul]
  linarith only [Real.sin_sq_add_cos_sq t]

theorem norm_phase (t : ℝ) : ‖Complex.exp (Complex.I * t) - 1‖^2 = jump t := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs]
  have h := jump_double (t/2)
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [h]
  ring

theorem mode_jump (m : ℕ) (t : ℝ) : mode m t * jump t = jump (m*t) := by
  let z := Complex.exp (Complex.I * t)
  have hz (n : ℕ) : Complex.exp (Complex.I * (t * (n : ℝ) : ℝ)) = z ^ n := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [mode, edge, ← norm_phase, ← mul_pow, ← norm_mul]
  simp only [hz]
  rw [geom_sum_mul, ← hz, norm_phase, mul_comm]

theorem test_factor (m : ℕ) (t : ℝ) :
    wave (test m) t = jump t * slow m t := by
  rw [wave_test,slow, ← mul_div_assoc,← mul_assoc,mul_comm (jump t),mode_jump,pow_two]

theorem integral_slow (hm : 0 < m) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, slow m t = 2 * Real.pi := by
  have hi : IntegrableOn (mode m) (Set.Icc (-Real.pi) Real.pi) :=
    (continuous_mode m).integrableOn_Icc
  have hj : IntegrableOn (fun t => mode m t * Real.cos (m*t)) (Set.Icc (-Real.pi) Real.pi) :=
    ((continuous_mode m).mul (by fun_prop)).integrableOn_Icc
  have he (t : ℝ) : slow m t = (2 * mode m t - 2 * (mode m t * Real.cos (m*t))) / (2*m) := by
    unfold slow jump
    ring
  simp_rw [he]
  rw [integral_div, integral_sub (hi.const_mul 2) (hj.const_mul 2),
    integral_const_mul,integral_const_mul, mode_cosine, integral_mode, Nat.sub_self,Nat.cast_zero]
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  field_simp
  ring

theorem slow_le_sin_sq (he : Even m) : ∃ B : ℝ, 0 < B ∧
    ∀ t : ℝ, slow m t ≤ B * Real.sin t ^ 2 := by
  obtain ⟨l,hl⟩ := he
  let C := (m : ℝ)^2 * ((l : ℝ)^2 * 4) / (2*m)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C+1, by positivity, fun t => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))
  have ht : jump (m*t) = mode l (2*t) * (4 * Real.sin t ^2) := by
    rw [← jump_double,mode_jump,hl,Nat.cast_add]
    congr 1
    ring
  rw [slow, ht]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul (mode_le m t)
      (mul_le_mul_of_nonneg_right (mode_le l (2*t)) (by positivity))
      (mul_nonneg (mode_nonneg _ _) (by positivity)) (sq_nonneg _))
    (by positivity : (0 : ℝ) ≤ 2*m)) ?_
  exact le_of_eq (by unfold C; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
