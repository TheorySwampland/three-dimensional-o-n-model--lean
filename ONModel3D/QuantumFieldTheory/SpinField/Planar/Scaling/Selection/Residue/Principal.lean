module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Axis
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! A short path from a real stationary point. In a chart over the
origin, shrink a smallest active coordinate. A single exponent works
when the total degrees in all charts have a common upper bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Set Filter NormedSpace
open scoped Topology

variable {ι : Type*} [Fintype ι] {α : ι →₀ ℕ} {y : ι → ℝ} {i : ι}
    {r t K : ℝ} {N : ℕ}

def Smallest (α : ι →₀ ℕ) (y : ι → ℝ) (i : ι) : Prop :=
  0 < α i ∧ ∀ j, 0 < α j → |y i| ≤ |y j|

omit [Fintype ι] in
theorem exists_smallest (hα : α ≠ 0) (y : ι → ℝ) : ∃ i, Smallest α y i := by
  obtain ⟨i, hi, hm⟩ := α.support.exists_min_image (fun i => |y i|)
    (Finsupp.support_nonempty_iff.mpr hα)
  exact ⟨i, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi),
    fun j hj => hm j (Finsupp.mem_support_iff.mpr hj.ne')⟩

theorem Smallest.power (hs : Smallest α y i) : |y i| ^ α.degree ≤ |mono α y| := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum, mono,
    ← Real.norm_eq_abs (∏ j, y j ^ α j), norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (abs_nonneg _) _) fun j _ => ?_
  rw [norm_pow, Real.norm_eq_abs]
  rcases Nat.eq_zero_or_pos (α j) with hj | hj
  · simp [hj]
  exact pow_le_pow_left₀ (abs_nonneg _) (hs.2 j hj) _

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {h b : (ι → ℝ) → H}

/-- The residual h here is already pulled back to the chart. The
analytic unit need not be scalar. -/
structure Principal (h : (ι → ℝ) → H) (α : ι →₀ ℕ) (r K : ℝ) : Prop where
  active : α ≠ 0
  radius : 0 < r
  constant : 0 ≤ K
  unit : ∀ y, ‖y‖ ≤ r → ∃ b : H, h y = mono α y • b ∧ ‖b‖ ≤ K ∧ 1 ≤ K * ‖b‖

/-- The chart bounds follow from a germ identity and the nonvanishing
of its unit at the center. -/
theorem principal_of_germ (hα : α ≠ 0) (hb : ContinuousAt b 0) (hn : b 0 ≠ 0)
    (he : h =ᶠ[𝓝 0] fun y => mono α y • b y) :
    ∃ r K, Principal h α r K := by
  have hp := norm_pos_iff.mpr hn
  let K := max (‖b 0‖ + 1) (‖b 0‖ / 2)⁻¹
  have hk : 0 ≤ K := (add_nonneg hp.le zero_le_one).trans (le_max_left _ _)
  have hu := hb.norm.tendsto.eventually_le_const (lt_add_one _)
  have hl := hb.norm.tendsto.eventually_const_le (half_lt_self hp)
  obtain ⟨r, hr, hu'⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp (he.and (hu.and hl))
  refine ⟨r, K, hα, hr, hk, ?_⟩
  intro y hy
  obtain ⟨h₁, h₂, h₃⟩ := hu' (show y ∈ Metric.closedBall (0 : ι → ℝ) r by
    rwa [Metric.mem_closedBall, dist_zero_right])
  refine ⟨b y, h₁, h₂.trans (le_max_left _ _), ?_⟩
  exact (inv_mul_cancel₀ (half_pos hp).ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) h₃ (half_pos hp).le hk)

variable (hh : Principal h α r K)
include hh

theorem Principal.lower (hy : ‖y‖ ≤ r) : |mono α y| ≤ K * ‖h y‖ := by
  obtain ⟨b, he, _, hl⟩ := hh.unit y hy
  rw [he, norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) hl

theorem Principal.upper (hy : ‖y‖ ≤ r) : ‖h y‖ ≤ K * |mono α y| := by
  obtain ⟨b, he, hu, _⟩ := hh.unit y hy
  rw [he, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

theorem Principal.short (hs : Smallest α y i) (hN : α.degree ≤ N)
    (hy : ‖y‖ ≤ r) (hy' : ‖y‖ ≤ 1) :
    |y i| ≤ K ^ (N : ℝ)⁻¹ * ‖h y‖ ^ (N : ℝ)⁻¹ := by
  have hi : |y i| ≤ 1 := (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm y i).trans hy')
  have hn : 0 < N := hs.1.trans_le ((Finsupp.le_degree i α).trans hN)
  have hp := (pow_le_pow_of_le_one (abs_nonneg _) hi hN).trans (hs.power.trans (hh.lower hy))
  have hr := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hp
    (inv_nonneg.mpr (Nat.cast_nonneg N) : 0 ≤ (N : ℝ)⁻¹)
  rwa [Real.pow_rpow_inv_natCast (abs_nonneg _) hn.ne',
    Real.mul_rpow hh.constant (norm_nonneg _)] at hr

variable [DecidableEq ι]

theorem Principal.sublevel (hi : 0 < α i) (hy : ‖y‖ ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖h (axis y i t)‖ ≤ K ^ 2 * ‖h y‖ := by
  have hm := (mono_axis_le hi y ht).trans (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  rw [sq, mul_assoc]
  exact (hh.upper ((axis_norm y i ht).trans hy)).trans
    (mul_le_mul_of_nonneg_left (hm.trans (hh.lower hy)) hh.constant)

theorem Principal.start (hi : 0 < α i) (hy : ‖y‖ ≤ r) : h (axis y i 0) = 0 := by
  obtain ⟨b, he, _⟩ := hh.unit _ ((axis_norm y i (left_mem_Icc.mpr zero_le_one)).trans hy)
  rw [he, mono_axis, zero_pow hi.ne', zero_mul, zero_smul]

/-- The starting point is on a straight stationary arc of common
parameter radius r. Its parameter ‖axis y i 0‖ tends to zero with y. -/
theorem Principal.stationary (hi : 0 < α i) (y : ι → ℝ) (ht : |t| ≤ r) :
    h (t • normalize (axis y i 0)) = 0 := by
  have hn : ‖normalize (axis y i 0)‖ ≤ 1 := by
    by_cases hz : axis y i 0 = 0
    · simp [hz]
    exact (norm_normalize hz).le
  have hu : ‖t • normalize (axis y i 0)‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans ht
  obtain ⟨b, he, _⟩ := hh.unit _ hu
  rw [he, mono, Finset.prod_eq_zero (Finset.mem_univ i) (by
    simp [NormedSpace.normalize, axis, hi.ne']), zero_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
