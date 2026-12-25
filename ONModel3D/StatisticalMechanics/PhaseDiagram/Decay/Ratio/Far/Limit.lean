module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far.Newton
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Axis

/-! The first line of summable/loss.md (3): the two-point function of the smooth
source and a Laplace window tends to a positive constant, uniformly over all
later windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far

open Filter MeasureTheory
open Duration (Window two)
open Radial (square rad newton mass)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem norm_point (R : ℕ) (x : Site) : ‖Tensor.point R x‖ = Real.sqrt (square x) / R := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) R),
    ← Real.sqrt_div (Radial.square_nonneg x), square, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    rw [Real.norm_eq_abs, sq_abs]
    exact div_pow _ _ 2

/-- The two-point function is the smoothed Newton kernel up to a small part of its size. -/
theorem charge_newton (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hn : Newtonian i j ν)
    {A : ℝ} (hA : 0 < A) (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A))
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ R : ℕ in atTop, ∀ z : Site, R ≤ 4 * rad z → rad z ≤ 4 * R →
      |charge i j 1 ν z - A * newton z| ≤ δ * (A + 6) / R := by
  have h1 := hn (1 / 4) 8 δ (by norm_num) hδ
  have h2 := ha.eventually (Metric.closedBall_mem_nhds A (lt_min hδ one_pos))
  have h3 : ∀ᶠ R : ℕ in atTop, 25600 * A / δ ≤ R := tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with R h1 h2 h3 hR z hz1 hz2
  rw [Real.dist_eq, le_min_iff] at h2
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have hR1 : (0:ℝ) < R := by linarith
  have hg : 0 < axial i j ν R := Growth.charge_axis_pos h hij one_ne_zero R
  set g := axial i j ν R
  have hz1 : (R:ℝ) ≤ 4 * rad z := by exact_mod_cast hz1
  have hz2 : (rad z:ℝ) ≤ 4 * R := by exact_mod_cast hz2
  have hrz : (0:ℝ) < rad z := by linarith
  set s := Real.sqrt (square z)
  have hs1 : (rad z:ℝ) ≤ s := Real.le_sqrt_of_sq_le (Radial.rad_sq_le_square z)
  have hs2 : s ≤ 2 * rad z := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Radial.square_le z]⟩
  have hs0 : 0 < s := by linarith
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0, Radial.rad_zero, Nat.cast_zero] at hrz
    exact lt_irrefl _ hrz
  have e1 := h1 z (by rw [norm_point, le_div_iff₀ hR1]; linarith)
    (by rw [norm_point, div_le_iff₀ hR1]; linarith)
  rw [norm_point, inv_div] at e1
  have e2 := Radial.newton_sub_inverse hz0
  have e3 : |charge i j 1 ν z - g * (R / s)| ≤ δ * g := by
    have : charge i j 1 ν z - g * (R / s) = g * (charge i j 1 ν z / g - R / s) := by
      field_simp
    rw [this, abs_mul, abs_of_pos hg, mul_comm δ]
    exact mul_le_mul_of_nonneg_left e1 hg.le
  have e4 : δ * g ≤ δ * (A + 1) / R := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    rw [le_div_iff₀ hR1]
    linarith [(abs_le.mp h2.2).2]
  have hsR : 1 / s ≤ 4 / R := by
    rw [div_le_div_iff₀ hs0 hR1]
    linarith
  have e5 : |g * (R / s) - A * (1 / s)| ≤ δ * (4 / R) := by
    have : g * (R / s) - A * (1 / s) = (R * g - A) * (1 / s) := by ring
    rw [this, abs_mul, abs_of_pos (by positivity : 0 < 1 / s)]
    exact mul_le_mul h2.1 hsR (by positivity) hδ.le
  have e6 : |A * (1 / s) - A * newton z| ≤ δ / R := by
    rw [← mul_sub, abs_mul, abs_of_pos hA, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left e2 hA.le).trans ?_
    have h5 : (R:ℝ) ^ 3 / 64 ≤ (rad z:ℝ) ^ 3 := by
      calc (R:ℝ) ^ 3 / 64 = (R / 4) ^ 3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h6 : 25600 * A ≤ δ * R := by rwa [div_le_iff₀' hδ] at h3
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hR1]
    have h7 : 25600 * A * R ≤ δ * R ^ 3 := by
      calc 25600 * A * R ≤ δ * R * R := mul_le_mul_of_nonneg_right h6 hR1.le
        _ ≤ δ * R * R * R := le_mul_of_one_le_right (by positivity) hR0
        _ = _ := by ring
    have h8 := mul_le_mul_of_nonneg_left h5 hδ.le
    linarith
  have he : δ * (A + 6) / R = δ * (A + 1) / R + δ * (4 / R) + δ / R := by ring
  rw [he]
  have e3' := e3.trans e4
  rw [abs_le] at e3' e5 e6 ⊢
  constructor <;> linarith

/-- One label near the origin against a late Laplace window. -/
theorem point_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hn : Newtonian i j ν)
    {A : ℝ} (hA : 0 < A) (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b : ℕ in atTop, ∀ x ∈ box (2 ^ b / 1000),
      |∑ y ∈ box (2 ^ (b + 2)), wave b y * charge i j 1 ν (y - x) - A * (mass / 2)| ≤ ε := by
  obtain ⟨K, hK, hw⟩ := wave_mass
  have h1 := newton_limit (ε := ε / (2 * A)) (by positivity)
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2)).eventually
    (charge_newton h hij hn hA ha (δ := ε / (2 * K * (A + 6))) (by positivity))
  filter_upwards [h1, h2, eventually_ge_atTop 4] with b h1 h2 hb x hx
  have h1 := h1 x hx
  have hR : (0:ℝ) < 2 ^ b := by positivity
  have h3 : |∑ y ∈ box (2 ^ (b + 2)), wave b y * charge i j 1 ν (y - x) -
      A * ∑ y ∈ box (2 ^ (b + 2)), wave b y * newton (y - x)| ≤ ε / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ y ∈ box (2 ^ (b + 2)), |wave b y| * (ε / (2 * K * (A + 6)) * (A + 6) / 2 ^ b) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          rw [show wave b y * charge i j 1 ν (y - x) - A * (wave b y * newton (y - x)) =
            wave b y * (charge i j 1 ν (y - x) - A * newton (y - x)) by ring, abs_mul]
          by_cases hy : wave b y = 0
          · simp [hy]
          · have h4 := wave_range hb hx hy
            have := h2 (y - x) h4.1 h4.2
            push_cast at this
            exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = (∑ y ∈ box (2 ^ (b + 2)), |wave b y|) * (ε / (2 * K * 2 ^ b)) := by
          rw [← Finset.sum_mul]
          congr 1
          field_simp
      _ ≤ K * 2 ^ b * (ε / (2 * K * 2 ^ b)) := mul_le_mul_of_nonneg_right (hw b) (by positivity)
      _ = ε / 2 := by field_simp
  have h5 : |A * ∑ y ∈ box (2 ^ (b + 2)), wave b y * newton (y - x) - A * (mass / 2)| ≤ ε / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hA]
    refine (mul_le_mul_of_nonneg_left h1 hA.le).trans_eq ?_
    field_simp
  rw [abs_le] at h3 h5 ⊢
  constructor <;> linarith

/-- The first line of summable/loss.md (3). -/
theorem two_limit (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hn : Newtonian i j ν)
    {A : ℝ} (hA : 0 < A) (ha : Tendsto (fun R : ℕ => (R:ℝ) * axial i j ν R) atTop (𝓝 A))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a : ℕ in atTop, ∀ b, a ≤ b →
      |two i j ν (seed (2 ^ a / 1000)) (wave b) - A * (mass / 2)| ≤ ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (point_limit h hij hn hA ha hε)
  filter_upwards [eventually_ge_atTop M] with a haM b hab
  have hp : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have hB : box (2 ^ a / 1000) ⊆ box (2 ^ (b + 2)) := fun x hx => by
    rw [Radial.mem_box_iff] at hx ⊢
    have : 2 ^ (b + 2) = 4 * 2 ^ b := by ring
    omega
  rw [two_sum h.stationary ((seed_support _).trans hB) (wave_support b)]
  have h1 := sum_seed hB
  have h2 : ∑ x ∈ box (2 ^ (b + 2)), seed (2 ^ a / 1000) x *
      (∑ y ∈ box (2 ^ (b + 2)), wave b y * charge i j 1 ν (y - x)) - A * (mass / 2) =
      ∑ x ∈ box (2 ^ (b + 2)), seed (2 ^ a / 1000) x *
        (∑ y ∈ box (2 ^ (b + 2)), wave b y * charge i j 1 ν (y - x) - A * (mass / 2)) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  rw [h2]
  calc _ ≤ ∑ x ∈ box (2 ^ (b + 2)), seed (2 ^ a / 1000) x * ε := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (seed_nonneg _ x)]
        by_cases hx : x ∈ box (2 ^ a / 1000)
        · refine mul_le_mul_of_nonneg_left (hM b (haM.trans hab) x ?_) (seed_nonneg _ x)
          rw [Radial.mem_box_iff] at hx ⊢
          omega
        · rw [seed_apply, ite_eq_right hx]
          simp
    _ = ε := by rw [← Finset.sum_mul, h1, one_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Far
end
