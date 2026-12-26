module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Magnetic

/-! The two-point readings at unit distance fix the box density up to
constant factors. The one-step unit ratio then controls the logarithmic
growth of the box sum between all dyadic radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion

open Filter NonGaussian Threshold QFTInfra.Foundation
open Budget (dyadicLog)
open Harmonic.Magnetic (mesh vanishing)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

/-- The axial pair at distance one in physical space. -/
theorem axial_limit_at (hg : GridLimit ν z (powerKernel Δ)) :
    Tendsto (fun n : ℕ => (z (mesh n)).val ^ 2 * axial ν (2 ^ n)) atTop (𝓝 1) := by
  let x : Point 2 := Pi.single 0 1
  let u (n : ℕ) : Site := Pi.single 0 ((2 ^ n : ℕ) : ℤ)
  have hx : x ≠ 0 := by
    intro he
    have hh := congrFun he 0
    simp [x] at hh
  have hu (n : ℕ) : latticePoint (mesh n).val (u n) = x := by
    funext i
    change Harmonic.Spatial.point n (u n) i = _
    rw [Harmonic.Spatial.point_apply]
    by_cases hi : i = 0
    · subst i
      simp [u, x]
    · simp [u, x, hi]
  have hz (n : ℕ) : latticePoint (mesh n).val 0 = 0 := by
    funext i
    simp [latticePoint]
  have h := hg x 0 hx mesh (vanishing tendsto_id) u (fun _ => 0)
    (tendsto_const_nhds.congr fun n => (hu n).symm)
    (tendsto_const_nhds.congr fun n => (hz n).symm)
  have he : powerKernel Δ x 0 = 1 := by
    norm_num [powerKernel, Critical.Interaction.radius, x, Fin.sum_univ_three, Pi.single_apply]
  simpa only [he, sub_zero, axial, u] using h

@[expose] noncomputable def unitLog (z : UnitFn) (n : ℕ) : ℝ :=
  Real.logb 2 ((z (mesh n)).val ^ 2)

theorem unit_increment_at (h : Regular ν z Δ) :
    Tendsto (fun n => unitLog z (n + 1) - unitLog z n) atTop (𝓝 (2 * Δ)) := by
  have hm : Tendsto mesh atTop atBot := Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)
  have he (n : ℕ) : Dilation.mesh ⟨1 / 2, by norm_num⟩ (mesh n) = mesh (n + 1) := by
    apply Subtype.ext
    change 1 / 2 * ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (n + 1))⁻¹
    rw [one_div, pow_succ, mul_inv_rev]
  have hu : Tendsto (fun n => (z (mesh (n + 1))).val / (z (mesh n)).val)
      atTop (𝓝 ((1 / 2 : ℝ) ^ (-Δ))) :=
    ((h.ratio ⟨1 / 2, by norm_num⟩).comp hm).congr fun n =>
      congrArg (fun a => (z a).val / (z (mesh n)).val) (he n)
  have ht := (hu.pow 2).logb (b := 2) (by positivity)
  rw [Real.logb_pow, Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
    one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two] at ht
  norm_num at ht
  refine ht.congr fun n => ?_
  rw [div_pow, Real.logb_div (sq_pos_of_pos (z _).property).ne'
    (sq_pos_of_pos (z _).property).ne']
  rfl

/-- The axial bound and the comparison in the opposite direction
place the unit-adjusted density in a fixed interval of positive numbers. -/
theorem density_bounds_at (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ n : ℕ in atTop,
      L ≤ (z (mesh n)).val ^ 2 * A ν (2 ^ n) ∧ (z (mesh n)).val ^ 2 * A ν (2 ^ n) ≤ U := by
  obtain ⟨U, hU, hu⟩ := h.bound
  have hm : Tendsto mesh atTop atBot := Ratio.tendsto_atBot_of_vanishing (vanishing tendsto_id)
  have hc := Critical.pointDecayConstant_pos
  refine ⟨(1 / 2) / Critical.pointDecayConstant, U, by positivity, hU, ?_⟩
  filter_upwards [hm.eventually hu, (axial_limit_at hg).eventually_const_lt
    (by norm_num : (1 : ℝ) / 2 < 1)] with n hn hax
  rw [Harmonic.Magnetic.radius] at hn
  refine ⟨(div_le_iff₀' hc).mpr ?_, hn⟩
  have hb := axial_upper h.free (by positivity : 0 < (2 : ℕ) ^ n)
  rw [mul_div_assoc] at hb
  rw [mul_left_comm]
  exact hax.le.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))

theorem log_comparison_at (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |unitLog z n + (dyadicLog (boxSum ν) n - 3 * n)| ≤ C := by
  obtain ⟨L, U, hL, _, hb⟩ := density_bounds_at h hg
  obtain ⟨m, hm⟩ := eventually_atTop.mp hb
  let f (n : ℕ) := |unitLog z n + (dyadicLog (boxSum ν) n - 3 * n)|
  obtain ⟨k, _, hk⟩ := (Finset.Iic m).exists_max_image f ⟨m, Finset.mem_Iic.mpr le_rfl⟩
  refine ⟨max (f k) (max (-Real.logb 2 L) (Real.logb 2 U)), (abs_nonneg _).trans
    (le_max_left _ _), fun n => ?_⟩
  rcases le_total n m with hn | hn
  · exact (hk n (Finset.mem_Iic.mpr hn)).trans (le_max_left _ _)
  have hu := (hm n hn).1
  have hl := Real.logb_le_logb_of_le one_lt_two hL hu
  have hr := Real.logb_le_logb_of_le one_lt_two (hL.trans_le hu) (hm n hn).2
  have he : Real.logb 2 ((z (mesh n)).val ^ 2 * A ν (2 ^ n)) =
      unitLog z n + (dyadicLog (boxSum ν) n - 3 * n) := by
    rw [← Qualification.log_density h.free,
      Real.logb_mul (sq_pos_of_pos (z _).property).ne'
        (show 0 < A ν (2 ^ n) from boxDensity_pos h.free (by positivity)).ne']
    rfl
  rw [he] at hl hr
  apply le_trans _ (le_max_right _ _)
  exact abs_le.mpr ⟨(neg_le.mpr (le_max_left _ _)).trans hl, hr.trans (le_max_right _ _)⟩

private theorem unit_bounds_at (h : Regular ν z Δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℕ, i ≤ j →
      |unitLog z j - unitLog z i - 2 * Δ * ((j : ℝ) - i)| ≤ D + ε * ((j : ℝ) - i) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (unit_increment_at h) ε hε)
  let f (n : ℕ) := |unitLog z n - 2 * Δ * n|
  obtain ⟨k, _, hk⟩ := (Finset.Iic m).exists_max_image f ⟨m, Finset.mem_Iic.mpr le_rfl⟩
  have hfk : 0 ≤ f k := abs_nonneg _
  refine ⟨2 * f k, by positivity, fun i j hij => ?_⟩
  induction j, hij using Nat.le_induction with
  | base => simpa only [sub_self, mul_zero, sub_zero, abs_zero, add_zero] using
      (show 0 ≤ 2 * f k by positivity)
  | succ j hij ih =>
    rcases lt_or_ge j m with hj | hj
    · have hi' := abs_le.mp (hk i (Finset.mem_Iic.mpr (hij.trans hj.le)))
      have hj' := abs_le.mp (hk (j + 1) (Finset.mem_Iic.mpr hj))
      have he := mul_nonneg hε.le (sub_nonneg.mpr (Nat.cast_le.mpr (Nat.le_succ_of_le hij) :
        (i : ℝ) ≤ ↑(j + 1)))
      exact abs_le.mpr ⟨by linarith only [hi'.1, hj'.2, hi'.2, hj'.1, he],
        by linarith only [hi'.1, hj'.2, he]⟩
    · have hh := hm j hj
      rw [Real.dist_eq] at hh
      rw [Nat.cast_succ]
      exact abs_le.mpr ⟨by linarith only [(abs_le.mp ih).1, (abs_lt.mp hh).1],
        by linarith only [(abs_le.mp ih).2, (abs_lt.mp hh).2]⟩

/-- On every pair of dyadic scales the ordinary mass varies with exponent
`3 - 2 * Δ`, allowing an arbitrarily small loss and a uniform constant. -/
theorem ordinary_bounds_at (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℕ, i ≤ j →
      |dyadicLog (boxSum ν) j - dyadicLog (boxSum ν) i - (3 - 2 * Δ) * ((j : ℝ) - i)| ≤
        D + ε * ((j : ℝ) - i) := by
  obtain ⟨C, hC, hc⟩ := log_comparison_at h hg
  obtain ⟨D, hD, hd⟩ := unit_bounds_at h hε
  refine ⟨D + 2 * C, by positivity, fun i j hij => ?_⟩
  have hi := abs_le.mp (hc i)
  have hj := abs_le.mp (hc j)
  have hu := abs_le.mp (hd i j hij)
  exact abs_le.mpr ⟨by linarith only [hi.2, hj.1, hu.2], by linarith only [hi.1, hj.2, hu.1]⟩

/-- The ordinary dyadic mass has the critical logarithmic exponent. -/
theorem ordinary_slope_at (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ)) :
    Tendsto (fun n : ℕ => dyadicLog (boxSum ν) n / (n : ℝ)) atTop (𝓝 (3 - 2 * Δ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨D, _, hd⟩ := ordinary_bounds_at h hg (half_pos hε)
  have ht := tendsto_const_div_atTop_nhds_zero_nat (D + |dyadicLog (boxSum ν) 0|)
  filter_upwards [ht.eventually_lt_const (half_pos hε), eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
  have he := hd 0 n (Nat.zero_le _)
  rw [Nat.cast_zero, sub_zero] at he
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hp, div_lt_iff₀ hp]
  rw [div_lt_iff₀ hp] at hn
  exact ⟨by linarith only [hn, (abs_le.mp he).1, neg_le_abs (dyadicLog (boxSum ν) 0)],
    by linarith only [hn, (abs_le.mp he).2, le_abs_self (dyadicLog (boxSum ν) 0)]⟩

theorem axial_limit (hg : GridLimit ν z (powerKernel (3 / 4))) :
    Tendsto (fun n : ℕ => (z (mesh n)).val ^ 2 * axial ν (2 ^ n)) atTop (𝓝 1) :=
  axial_limit_at hg

private theorem unit_increment (h : Regular ν z (3 / 4)) :
    Tendsto (fun n => unitLog z (n + 1) - unitLog z n) atTop (𝓝 (3 / 2)) := by
  simpa only [show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] using unit_increment_at h

theorem density_bounds (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4))) :
    ∃ L U : ℝ, 0 < L ∧ 0 < U ∧ ∀ᶠ n : ℕ in atTop,
      L ≤ (z (mesh n)).val ^ 2 * A ν (2 ^ n) ∧ (z (mesh n)).val ^ 2 * A ν (2 ^ n) ≤ U :=
  density_bounds_at h hg

private theorem log_comparison (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |unitLog z n + (dyadicLog (boxSum ν) n - 3 * n)| ≤ C :=
  log_comparison_at h hg

private theorem unit_bounds (h : Regular ν z (3 / 4)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℕ, i ≤ j →
      |unitLog z j - unitLog z i - 3 / 2 * ((j : ℝ) - i)| ≤ D + ε * ((j : ℝ) - i) := by
  simpa only [show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] using unit_bounds_at h hε

theorem ordinary_bounds (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℕ, i ≤ j →
      |dyadicLog (boxSum ν) j - dyadicLog (boxSum ν) i - 3 / 2 * ((j : ℝ) - i)| ≤
        D + ε * ((j : ℝ) - i) := by
  simpa only [show 3 - 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] using ordinary_bounds_at h hg hε

theorem ordinary_slope (h : Regular ν z (3 / 4)) (hg : GridLimit ν z (powerKernel (3 / 4))) :
    Tendsto (fun n : ℕ => dyadicLog (boxSum ν) n / (n : ℝ)) atTop (𝓝 (3 / 2)) := by
  simpa only [show 3 - 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] using ordinary_slope_at h hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion
