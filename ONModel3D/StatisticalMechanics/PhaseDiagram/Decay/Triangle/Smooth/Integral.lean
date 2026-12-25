module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth.Kernel
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-! The square of the resolvent of the lattice Laplacian at the scale `m` has integral of the
order of the inverse cube of `m`, plateau/border.md. The bound is a product over the three
momentum coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth

open MeasureTheory
open Real hiding Angle
open Walk (Angle Cube grid circle symbol)

/-- One factor of the majorant. -/
def bump (t : ℝ) : ℝ := (1 + t ^ 2) ^ (-(2 / 3) : ℝ)

theorem bump_pos (t : ℝ) : 0 < bump t := rpow_pos_of_pos (by positivity) _

theorem continuous_bump : Continuous bump :=
  (by fun_prop : Continuous fun t : ℝ => 1 + t ^ 2).rpow_const fun t => .inl (by positivity)

theorem integrable_bump : Integrable bump := by
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 4 / 3)
    (by rw [Module.finrank_self]; norm_num)
  refine h.congr (.of_forall fun t => ?_)
  simp only [bump, norm_eq_abs, sq_abs]
  norm_num

/-- The integral of one factor at the scale `m`. -/
theorem integral_bump {m : ℝ} (hm : 0 < m) :
    ∫ x : Angle, bump (m / 2 * x.val) ∂circle ≤ (∫ t, bump t) / m := by
  have hm2 : m / 2 ≠ 0 := by positivity
  have h0 : 0 ≤ ∫ t, bump t := integral_nonneg fun t => (bump_pos t).le
  rw [Walk.integral_circle (f := fun x => bump (m / 2 * x)) (continuous_bump.comp (by fun_prop)),
    intervalIntegral.integral_of_le Walk.angle_order]
  have h1 : ∫ x in Set.Ioc (-π) π, bump (m / 2 * x) ≤ ∫ x, bump (m / 2 * x) :=
    setIntegral_le_integral (integrable_bump.comp_mul_left' hm2)
      (.of_forall fun x => (bump_pos _).le)
  rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  refine h1.trans ?_
  rw [show (m / 2)⁻¹ * ∫ t, bump t = (∫ t, bump t) / m * 2 by field_simp]
  exact mul_le_mul_of_nonneg_left (by linarith [pi_gt_three]) (by positivity)

theorem sq_le_cos (x : Angle) : (x.val / 2) ^ 2 ≤ 2 * (1 - cos x.val) := by
  have h := cos_le_one_sub_mul_cos_sq (abs_le.mpr x.2)
  have hp : 1 / 8 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_four, pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg x.val)]

theorem rate_eq (p : Cube) : rate p =
    2 * (1 - cos p.1.1.val) + 2 * (1 - cos p.1.2.val) + 2 * (1 - cos p.2.val) := by
  rw [rate, symbol]
  ring

theorem rate_nonneg (p : Cube) : 0 ≤ rate p := by
  rw [rate_eq]
  linarith [cos_le_one p.1.1.val, cos_le_one p.1.2.val, cos_le_one p.2.val]

theorem rate_le (p : Cube) : rate p ≤ 12 := by
  rw [rate_eq]
  linarith [neg_one_le_cos p.1.1.val, neg_one_le_cos p.1.2.val, neg_one_le_cos p.2.val]

theorem resolvent_le (m : ℝ) (p : Cube) : ((1 + m ^ 2 * rate p) ^ 2)⁻¹ ≤
    bump (m / 2 * p.1.1.val) * bump (m / 2 * p.1.2.val) * bump (m / 2 * p.2.val) := by
  have hr := mul_nonneg (sq_nonneg m) (rate_nonneg p)
  set A := 1 + m ^ 2 * rate p with hA
  have hA0 : 0 < A := by linarith
  have hc (x : Angle) (h : 2 * (1 - cos x.val) ≤ rate p) :
      A ^ (-(2 / 3) : ℝ) ≤ bump (m / 2 * x.val) := by
    refine rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
    have := mul_le_mul_of_nonneg_left ((sq_le_cos x).trans h) (sq_nonneg m)
    rw [hA]
    linarith [show (m / 2 * x.val) ^ 2 = m ^ 2 * (x.val / 2) ^ 2 by ring]
  have h1 := cos_le_one p.1.1.val
  have h2 := cos_le_one p.1.2.val
  have h3 := cos_le_one p.2.val
  have he : (A ^ 2)⁻¹ = A ^ (-(2 / 3) : ℝ) * A ^ (-(2 / 3) : ℝ) * A ^ (-(2 / 3) : ℝ) := by
    rw [← rpow_add hA0, ← rpow_add hA0, ← rpow_natCast, ← rpow_neg hA0.le]
    norm_num
  have hn : 0 ≤ A ^ (-(2 / 3) : ℝ) := rpow_nonneg hA0.le _
  rw [he]
  have g1 := hc p.1.1 (by rw [rate_eq]; linarith)
  have g2 := hc p.1.2 (by rw [rate_eq]; linarith)
  have g3 := hc p.2 (by rw [rate_eq]; linarith)
  exact mul_le_mul (mul_le_mul g1 g2 hn (bump_pos _).le) g3 hn
    (mul_pos (bump_pos _) (bump_pos _)).le

theorem continuous_resolvent (m : ℝ) :
    Continuous fun p : Cube => ((1 + m ^ 2 * rate p) ^ 2)⁻¹ := by
  refine Continuous.inv₀ ?_ fun p => ?_
  · have := continuous_rate
    fun_prop
  · have := mul_nonneg (sq_nonneg m) (rate_nonneg p)
    positivity

/-- The squared resolvent at the scale `m`. -/
theorem integral_resolvent : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℝ, 0 < m →
    ∫ p, ((1 + m ^ 2 * rate p) ^ 2)⁻¹ ∂grid ≤ K / m ^ 3 := by
  refine ⟨(∫ t, bump t) ^ 3, pow_nonneg (integral_nonneg fun t => (bump_pos t).le) _,
    fun m hm => ?_⟩
  let g (x : Angle) := bump (m / 2 * x.val)
  have hg : Continuous g := continuous_bump.comp (by fun_prop)
  have hG : Continuous fun p : Cube => g p.1.1 * g p.1.2 * g p.2 := by fun_prop
  have he : ∫ p, g p.1.1 * g p.1.2 * g p.2 ∂grid = (∫ x, g x ∂circle) ^ 3 := by
    rw [grid, integral_prod_mul (fun z : Angle × Angle => g z.1 * g z.2) g,
      integral_prod_mul g g, pow_succ, sq]
  calc _ ≤ ∫ p, g p.1.1 * g p.1.2 * g p.2 ∂grid :=
        integral_mono ((continuous_resolvent m).integrable_of_hasCompactSupport (.of_compactSpace _))
          (hG.integrable_of_hasCompactSupport (.of_compactSpace _)) (resolvent_le m)
    _ ≤ ((∫ t, bump t) / m) ^ 3 := he.trans_le
        (pow_le_pow_left₀ (integral_nonneg fun x => (bump_pos _).le) (integral_bump hm) 3)
    _ = _ := div_pow _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Smooth
end
