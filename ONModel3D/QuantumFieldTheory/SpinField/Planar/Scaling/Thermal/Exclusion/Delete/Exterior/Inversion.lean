module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radial
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Radial special conformal derivatives turn into ordinary derivatives
in the inverted coordinate. The rough decay with exponent d then
becomes the same singular power for every inverted derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radial

open Set Filter
open scoped Topology
variable {f : ℝ → ℝ} {a x d M : ℝ} {n : ℕ}

/-- Special conformal generator along the positive coordinate ray. -/
def generator (d : ℝ) (f : ℝ → ℝ) (y : ℝ) := y ^ 2 * deriv f y + 2 * d * y * f y

def jet (d : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => generator d (jet d f n)

def inverted (d : ℝ) (f : ℝ → ℝ) (x : ℝ) := x ^ (-(2 * d)) * f x⁻¹

theorem analytic_jet (h : AnalyticAt ℝ f x) (d : ℝ) (n : ℕ) :
    AnalyticAt ℝ (jet d f n) x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change AnalyticAt ℝ (fun y => y ^ 2 * deriv (jet d f n) y +
      2 * d * y * jet d f n y) x
    exact ((analyticAt_id.pow 2).mul ih.deriv).add ((analyticAt_const.mul analyticAt_id).mul ih)

theorem derivative (h : DifferentiableAt ℝ f x⁻¹) (hx : 0 < x) (d : ℝ) :
    HasDerivAt (inverted d f) (-inverted d (generator d f) x) x := by
  have hh := (hasDerivAt_id' x).rpow_const (p := -(2 * d)) (Or.inl hx.ne')
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-1 / x ^ 2) x :=
    (hasDerivAt_id' x).inv hx.ne'
  refine (hh.mul (h.hasDerivAt.comp x hi)).congr_deriv ?_
  simp only [inverted,generator,Function.comp_apply,Real.rpow_sub_one hx.ne']
  field_simp
  ring

theorem iterated (h : AnalyticAt ℝ f x⁻¹) (hx : 0 < x) (d : ℝ) (n : ℕ) :
    iteratedDeriv n (inverted d f) x = (-1) ^ n * inverted d (jet d f n) x := by
  induction n generalizing x with
  | zero => simp [jet]
  | succ n ih =>
    have ht : Tendsto (fun y : ℝ => y⁻¹) (𝓝 x) (𝓝 x⁻¹) :=
      (continuousAt_inv₀ hx.ne').tendsto
    have he : iteratedDeriv n (inverted d f) =ᶠ[𝓝 x]
        fun y => (-1) ^ n * inverted d (jet d f n) y := by
      filter_upwards [ht.eventually h.eventually_analyticAt,eventually_gt_nhds hx] with y hy hp
      exact ih hy hp
    rw [iteratedDeriv_succ,he.deriv_eq,
      ((derivative (analytic_jet h d n).differentiableAt hx d).const_mul ((-1 : ℝ) ^ n)).deriv,
      jet,pow_succ]
    ring

theorem growth (ha : 0 < a)
    (hf : ∀ y : ℝ, a⁻¹ ≤ y → AnalyticAt ℝ f y)
    (hb : ∀ k : ℕ, k ≤ n + 1 → ∀ y : ℝ, a⁻¹ ≤ y → |jet d f k y| ≤ M * y ^ (-d)) :
    Growth (inverted d f) a d M n := by
  have h (y : ℝ) (hy : y ∈ Ioc 0 a) : a⁻¹ ≤ y⁻¹ :=
    (inv_le_inv₀ ha hy.1).mpr hy.2
  constructor
  · intro y hy
    have hr : ContDiffAt ℝ (n+1 : ℕ) (fun x : ℝ => x ^ (-(2 * d))) y :=
      contDiffAt_id.rpow_const_of_ne hy.1.ne'
    have hi : ContDiffAt ℝ (n+1 : ℕ) (fun x : ℝ => x⁻¹) y := contDiffAt_id.inv hy.1.ne'
    exact hr.mul ((hf _ (h y hy)).contDiffAt.comp y hi)
  · intro k hk y hy
    rw [iterated (hf _ (h y hy)) hy.1, abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      inverted,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hy.1 _)]
    refine (mul_le_mul_of_nonneg_left (hb k hk _ (h y hy))
      (Real.rpow_pos_of_pos hy.1 _).le).trans_eq ?_
    rw [mul_left_comm,← Real.rpow_neg_eq_inv_rpow,neg_neg,← Real.rpow_add hy.1]
    ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Radial
end
