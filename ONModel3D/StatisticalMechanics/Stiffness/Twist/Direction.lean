module

public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Coordinate axes and sums of two axes as lattice directions, with their
levels and plane waves. At every nonzero momentum of the zone, and for every
site, one of these directions has both a phase increment of the order of the
momentum and a level of the order of the norm of the site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist

/-- The pair `(i,j)` is the axis `i` when `i = j` and the sum of two axes otherwise. -/
abbrev Dir : Type := Fin 3 × Fin 3

/-- The lattice vector normal to the planes of a direction. -/
def vec (v : Dir) : Site :=
  if v.1 = v.2 then Pi.single v.1 1 else Pi.single v.1 1 + Pi.single v.2 1

/-- The level of a site, normalized to increase by two along `vec v`. -/
def level (v : Dir) (x : Site) : ℤ := x v.1 + x v.2

theorem level_vec (v : Dir) : level v (vec v) = 2 := by
  revert v
  decide

theorem level_add (v : Dir) (x y : Site) : level v (x + y) = level v x + level v y := by
  simp only [level, Pi.add_apply]
  ring

theorem level_neg (v : Dir) (x : Site) : level v (-x) = -level v x := by
  simp only [level, Pi.neg_apply]
  ring

theorem level_sub (v : Dir) (x y : Site) : level v (x - y) = level v x - level v y := by
  simp only [level, Pi.sub_apply]
  ring

theorem level_smul (v : Dir) (n : ℤ) (x : Site) : level v (n • x) = n * level v x := by
  simp only [level, Pi.smul_apply, smul_eq_mul]
  ring

theorem abs_level_vec_le (u v : Dir) : |level u (vec v)| ≤ 2 := by
  revert u v
  decide

theorem norm_vec_le (v : Dir) : ‖vec v‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Int.norm_eq_abs]
  have h : |vec v i| ≤ 1 := by
    revert v i
    decide
  exact_mod_cast h

theorem abs_apply_le (x : Site) (i : Fin 3) : |(x i : ℝ)| ≤ ‖x‖ := by
  rw [← Int.norm_eq_abs]
  exact norm_le_pi_norm x i

theorem abs_level_le (v : Dir) (x : Site) : |(level v x : ℝ)| ≤ 2 * ‖x‖ := by
  rw [level, Int.cast_add, two_mul]
  exact (abs_add_le _ _).trans (add_le_add (abs_apply_le x _) (abs_apply_le x _))

theorem weight_add_le (x y : Site) : weight (x + y) ≤ weight x + ‖y‖ := by
  rw [weight, weight, add_assoc]
  exact add_le_add_right (norm_add_le x y) 1

/-- A step in one of the directions changes the weight by at most a factor two. -/
theorem weight_le_step (v : Dir) (x : Site) : weight x ≤ 2 * weight (x + vec v) := by
  have h := weight_add_le (x + vec v) (-vec v)
  rw [add_neg_cancel_right, norm_neg] at h
  linarith only [h, norm_vec_le v, one_le_weight (x + vec v)]

/-- The plane wave with momentum `k`. -/
def wave (k : Momentum) (x : Site) : ℂ :=
  Complex.exp (-(Complex.I * ((∑ i, k i * (x i : ℝ) : ℝ) : ℂ)))

theorem wave_add (k : Momentum) (x y : Site) : wave k (x + y) = wave k x * wave k y := by
  rw [wave, wave, wave, ← Complex.exp_add]
  congr 1
  push_cast [Pi.add_apply]
  simp only [mul_add, Finset.sum_add_distrib]
  ring

@[simp] theorem wave_zero (k : Momentum) : wave k 0 = 1 := by simp [wave]

theorem wave_eq (k : Momentum) (x : Site) :
    wave k x = Complex.exp (Complex.I * ((-∑ i, k i * (x i : ℝ) : ℝ) : ℂ)) := by
  rw [wave, Complex.ofReal_neg, mul_neg]

@[simp] theorem norm_wave (k : Momentum) (x : Site) : ‖wave k x‖ = 1 := by
  rw [wave_eq, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem wave_neg (k : Momentum) (x : Site) : wave k (-x) = (starRingEnd ℂ) (wave k x) := by
  rw [wave, wave, ← Complex.exp_conj]
  congr 1
  simp

theorem wave_ne_zero (k : Momentum) (x : Site) : wave k x ≠ 0 := Complex.exp_ne_zero _

theorem norm_wave_sub_one_le (k : Momentum) (x : Site) :
    ‖wave k x - 1‖ ≤ |∑ i, k i * (x i : ℝ)| := by
  rw [wave_eq]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_neg]

theorem norm_wave_sub_le (k l : Momentum) (x : Site) :
    ‖wave k x - wave l x‖ ≤ 3 * (‖k - l‖ * ‖x‖) := by
  have h : wave k x = wave (k - l) x * wave l x := by
    rw [wave, wave, wave, ← Complex.exp_add]
    congr 1
    push_cast [Pi.sub_apply]
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have h1 : wave k x - wave l x = (wave (k - l) x - 1) * wave l x := by rw [h]; ring
  rw [h1, norm_mul, norm_wave, mul_one]
  refine (norm_wave_sub_one_le _ _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  have hi (i : Fin 3) : |(k - l) i * (x i : ℝ)| ≤ ‖k - l‖ * ‖x‖ := by
    rw [abs_mul]
    exact mul_le_mul (norm_le_pi_norm (k - l) i) (abs_apply_le x i) (abs_nonneg _) (norm_nonneg _)
  refine (Finset.sum_le_sum fun i _ => hi i).trans_eq ?_
  simp

theorem continuous_wave (x : Site) : Continuous fun k => wave k x := by
  unfold wave
  fun_prop

/-- The phase increment along a direction. -/
def slope (k : Momentum) (v : Dir) : ℂ := wave k (-vec v) - 1

theorem norm_slope_le (k : Momentum) (v : Dir) : ‖slope k v‖ ≤ 3 * ‖k‖ := by
  have h := norm_wave_sub_le k 0 (-vec v)
  have h0 : wave 0 (-vec v) = 1 := by simp [wave]
  rw [h0, sub_zero, norm_neg] at h
  exact h.trans (by nlinarith only [norm_vec_le v, norm_nonneg k])

theorem slope_axis_lower {k : Momentum} (hk : k ∈ zone) (i : Fin 3) :
    |k i| / 2 ≤ ‖slope k (i,i)‖ := by
  have hi : |k i| ≤ Real.pi := abs_le.mpr ⟨hk.1 i, hk.2 i⟩
  have hw : slope k (i,i) = Complex.exp (Complex.I * (k i : ℂ)) - 1 := by
    rw [slope, wave_eq]
    congr 3
    simp [vec, Pi.single_apply]
  rw [hw, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two]
  have h := Real.mul_abs_le_abs_sin (x := k i / 2) (by
    rw [abs_div, abs_two]
    linarith only [hi])
  rw [abs_div, abs_two] at h
  have hp : (1:ℝ)/2 ≤ 2/Real.pi := by
    rw [div_le_div_iff₀ two_pos Real.pi_pos]
    linarith only [Real.pi_le_four]
  nlinarith only [h, mul_le_mul_of_nonneg_right hp (abs_nonneg (k i))]

theorem slope_axis_le (k : Momentum) {i j : Fin 3} (h : i ≠ j) :
    ‖slope k (i,i)‖ ≤ ‖slope k (i,j)‖ + ‖slope k (j,j)‖ := by
  have hw : slope k (i,i) * wave k (-vec (j,j)) = slope k (i,j) - slope k (j,j) := by
    have hv : -vec (i,j) = -vec (i,i) + -vec (j,j) := by
      simp only [vec, ite_eq_right h, ite_eq_left]
      abel
    rw [slope, slope, slope, hv, wave_add]
    ring
  have h1 := congrArg norm hw
  rw [norm_mul, norm_wave, mul_one] at h1
  rw [h1]
  exact norm_sub_le _ _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Twist
end
