module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Unit

/-!
# One-arm bounds down to coincident sites

The zero radius represents no resampling and costs one. Uniform bounds
for all larger radii follow by summing a magnetic row at the original
grid spacing. No regularity of the unit away from zero is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open Thermal.Dose (arm arm_nonneg)
open WallGate (Cost)

namespace SmallWindow

variable {C p : ℝ}

/-- Cost of resampling the strict interior of a box. At radius zero
we instead use the deterministic coordinate bound. -/
def armCost (r : ℕ) : ℝ :=
  if r = 0 then 1 else arm betaChi (box (r - 1)) 0

theorem armCost_nonneg (r : ℕ) : 0 ≤ armCost r := by
  unfold armCost
  split
  · exact zero_le_one
  · exact arm_nonneg Threshold.betaChi_pos.le (mem_box_norm.mpr (by simp))

private theorem arm_density (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℕ, armCost r ^ 2 ≤
      B * (boxSum ν (max r 1) / ((max r 1 : ℕ) : ℝ)^3) := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (Shell.Arm.bound hν hC hc)
  let f (r : ℕ) := boxSum ν (max r 1) / ((max r 1 : ℕ) : ℝ)^3
  have hf (r : ℕ) : 0 < f r :=
    div_pos (Threshold.boxSum_pos hν _) (by positivity)
  obtain ⟨L, hL⟩ := ((Set.finite_Iic N).image (fun r => armCost r ^ 2 / f r)).bddAbove
  refine ⟨max L ((32 * C)^2), lt_max_of_lt_right (by positivity : 0 < (32 * C) ^ 2), ?_⟩
  intro r
  rcases le_or_gt r N with hr | hr
  · exact (div_le_iff₀ (hf r)).mp ((hL (Set.mem_image_of_mem _
      (show r ∈ Set.Iic N from hr))).trans (le_max_left _ _))
  have hr' : 0 < r := by omega
  have ha : armCost r ≤ (32 * C) * Real.sqrt (f r) := by
    simpa only [armCost, ite_eq_right hr'.ne', f, max_eq_left (show 1 ≤ r from hr')] using hn r hr.le
  have hb := pow_le_pow_left₀ (armCost_nonneg r) ha 2
  rw [mul_pow, Real.sq_sqrt (hf r).le] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hf r).le)

private theorem box_density_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hp : 2 * Δ < p) (hp' : p < 3) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ r : ℕ, 0 < r →
      a.val * (r : ℝ) ≤ 1 →
      (z a).val ^ 2 * (boxSum ν r / (r : ℝ)^3) ≤ L * (a.val * (r : ℝ)) ^ (-p) := by
  obtain ⟨L, hL, hl⟩ := magnetic_row_bound hν hS h hp hp' 1
  refine ⟨L, hL, ?_⟩
  filter_upwards [hl] with a ha r hr hu
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hs : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have ha' : 0 < a.val := a.property
  have he := ha _ 0 0 (box r) (le_mul_of_one_le_right ha'.le hr') hu
    (fun i hi => by
      rw [sub_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (mem_box_norm.mp hi) ha'.le)
  simp only [sub_zero, ← Finset.mul_sum] at he
  apply le_of_mul_le_mul_left _ (pow_pos (mul_pos ha' hs) 3)
  calc
    _ = a.val ^ 3 * ((z a).val ^ 2 * boxSum ν r) := by field_simp
    _ ≤ L * (a.val * (r : ℝ)) ^ (3 - p) := he
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add (mul_pos ha' hs)]
      norm_num
      ring

/-- Squared arm cost, valid down to radius zero. -/
theorem arm_scale_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C)
    (hp : 2 * Δ < p) (hp' : p < 3) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ r : ℕ,
      a.val * ((max r 1 : ℕ) : ℝ) ≤ 1 →
      (z a).val ^ 2 * armCost r ^ 2 ≤ L * (a.val * ((max r 1 : ℕ) : ℝ)) ^ (-p) := by
  obtain ⟨B, hB, hb⟩ := arm_density hν hC hc
  obtain ⟨L, hL, hl⟩ := box_density_bound hν hS h hp hp'
  refine ⟨B * L, mul_pos hB hL, ?_⟩
  filter_upwards [hl] with a ha r hr
  refine (mul_le_mul_of_nonneg_left (hb r) (sq_nonneg (z a).val)).trans ?_
  rw [mul_left_comm, mul_assoc B L]
  exact mul_le_mul_of_nonneg_left (ha _ (by omega) hr) hB.le

/-- An arm at half the reference width pays for a single marked spin,
even for the finitely many coarsest widths. -/
theorem half_width_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hC : 0 < C)
    (hc : ∀ᶠ k : ℕ in atTop, Cost betaChi (box (4*k)) (box k) (cubeWall (4*k)) C) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℕ+, (z (inverseWidth R)).val * armCost (R.val / 2) ≤ A := by
  obtain ⟨L, hL, hl⟩ := arm_scale_bound hν hS h hC hc (p := 2)
    (by linarith only [h.upper]) (by norm_num)
  obtain ⟨N, hn⟩ := eventually_atTop.mp (tendsto_inverseWidth.eventually hl)
  obtain ⟨J, hJ, hj⟩ := finite_width_bound
    (fun R => (z (inverseWidth R)).val * armCost (R.val / 2)) N
  refine ⟨max J (Real.sqrt (L * (1 / 3 : ℝ) ^ (-(2 : ℝ)))), lt_max_of_lt_left hJ, ?_⟩
  intro R
  rcases le_total R N with hr | hr
  · exact (hj R hr).trans (le_max_left _ _)
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  let r := max (R.val / 2) 1
  have ha : (inverseWidth R).val * (r : ℝ) ≤ 1 := by
    change (R.val : ℝ)⁻¹ * _ ≤ _
    rw [inv_mul_le_iff₀ hR, mul_one]
    exact_mod_cast (show r ≤ R.val by unfold r; have := R.pos; omega)
  have hb : (1 / 3 : ℝ) ≤ (inverseWidth R).val * (r : ℝ) := by
    change _ ≤ (R.val : ℝ)⁻¹ * _
    rw [le_inv_mul_iff₀ hR, mul_one_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
    exact_mod_cast (show R.val ≤ r * 3 by unfold r; omega)
  refine le_trans ?_ (le_max_right _ _)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (hn R hr (R.val / 2) ha).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hb (by norm_num)) hL.le)

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
