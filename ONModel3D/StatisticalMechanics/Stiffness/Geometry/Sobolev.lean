module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Power
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Loomis

/-! The Sobolev--Poincaré inequality on lattice cubes for every power between
one and three, with a constant independent of the side. The endpoint inequality
is applied to a power of the centred function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {p : ℝ}

/-- The sums here are not normalized: the inequality is scale invariant. -/
theorem sobolev (hp : 1 ≤ p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) :
    (∑ x ∈ cube a n, |u x - mean (cube a n) u| ^ (3*p/(3-p))) ^ ((3-p)/(3*p)) ≤
      sobolevConst p * (∑ e ∈ bondsIn (cube a n), slope u e ^ p) ^ (1/p) := by
  have h₃ : 0 < 3 - p := by linarith
  have hp₀ : 0 < p := by linarith
  let v (x : Site) : ℝ := |u x - mean (cube a n) u|
  have hv (x : Site) : 0 ≤ v x := abs_nonneg _
  let X := ∑ x ∈ cube a n, v x ^ (3*p/(3-p))
  let K := sobolevConst p * (∑ e ∈ bondsIn (cube a n), slope u e ^ p) ^ (1/p)
  have hK : 0 ≤ K := mul_nonneg (sobolevConst_pos hp hp').le
    (Real.rpow_nonneg (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _) _)
  have hX : 0 ≤ X := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _
  change X ^ ((3-p)/(3*p)) ≤ K
  rcases hX.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (div_pos h₃ (by linarith)).ne']
    exact hK
  have hg := gagliardo (a := a) hn (f := fun x => v x ^ (2*p/(3-p)))
    fun x => Real.rpow_nonneg (hv x) _
  have hl : X ≤ (X ^ (1-1/p) * K) ^ (3/2:ℝ) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) (hg.trans
      (Real.rpow_le_rpow ?_ (power_level hp hp' hn u) (by norm_num)))
    · rw [← Real.rpow_mul (hv x)]
      congr 1
      field_simp
    · exact add_nonneg (div_nonneg (Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _)
        (Nat.cast_nonneg n)) (Finset.sum_nonneg fun e _ => slope_nonneg _ e)
  have hY := Real.rpow_pos_of_pos h (1-1/p)
  have h₂ := Real.rpow_le_rpow hX hl (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_mul (mul_nonneg hY.le hK), show (3/2:ℝ)*(2/3) = 1 by norm_num, Real.rpow_one] at h₂
  have he : X ^ (2/3:ℝ) = X ^ (1-1/p) * X ^ ((3-p)/(3*p)) := by
    rw [← Real.rpow_add h]
    congr 1
    field_simp
    ring
  rw [he] at h₂
  exact le_of_mul_le_mul_left h₂ hY

theorem sobolev_exponent (hp : 1 ≤ p) (hp' : p < 3) :
    (3*p/(3-p))⁻¹ = (3-p)/(3*p) ∧ 1/p = (3-p)/(3*p) + 1/3 := by
  have : 0 < 3 - p := by linarith
  have : 0 < p := by linarith
  constructor
  · rw [inv_div]
  · field_simp
    ring

/-- The normalized form: averages over the cube and slopes in units of the side. -/
theorem sobolev_mean (hp : 1 ≤ p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) :
    (mean (cube a n) fun x => |u x - mean (cube a n) u| ^ (3*p/(3-p))) ^ ((3-p)/(3*p)) ≤
      sobolevConst p * (n * ((∑ e ∈ bondsIn (cube a n), slope u e ^ p) / (n:ℝ)^3) ^ (1/p)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have hE : 0 ≤ ∑ e ∈ bondsIn (cube a n), slope u e ^ p :=
    Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  have hX : 0 ≤ ∑ x ∈ cube a n, |u x - mean (cube a n) u| ^ (3*p/(3-p)) :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (abs_nonneg _) _
  have hs := sobolev hp hp' (a := a) hn u
  rw [mean, cube_card_real, Real.div_rpow hX hc.le, Real.div_rpow hE hc.le,
    (sobolev_exponent hp hp').2, Real.rpow_add hc, div_le_iff₀ (Real.rpow_pos_of_pos hc _)]
  have h₃ : ((n:ℝ)^3)^(1/3:ℝ) = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    norm_num
  rw [h₃, ← (sobolev_exponent hp hp').2]
  refine hs.trans (le_of_eq ?_)
  have := (Real.rpow_pos_of_pos hc ((3-p)/(3*p))).ne'
  field_simp

/-- The first-power Poincaré inequality. -/
theorem poincare_one (hn : 0 < n) (u : Site → ℝ) :
    ∑ x ∈ cube a n, |u x - mean (cube a n) u| ≤ 3*n * ∑ e ∈ bondsIn (cube a n), slope u e := by
  simpa using poincare (a := a) le_rfl hn u

/-- The case with square on the left, continuity/road.md section 3. -/
theorem sobolev_square (hn : 0 < n) (u : Site → ℝ) :
    ∑ x ∈ cube a n, (u x - mean (cube a n) u)^2 ≤
      121 * (∑ e ∈ bondsIn (cube a n), slope u e ^ (6/5:ℝ)) ^ (5/3:ℝ) := by
  have h := sobolev (p := 6/5) (by norm_num) (by norm_num) (a := a) hn u
  rw [show 3*(6/5:ℝ)/(3-6/5) = (2:ℕ) by norm_num, show (3-6/5:ℝ)/(3*(6/5)) = 1/2 by norm_num,
    show sobolevConst (6/5) = 11 by norm_num [sobolevConst], ← Real.sqrt_eq_rpow] at h
  simp only [Real.rpow_natCast, sq_abs] at h
  have hE : 0 ≤ ∑ e ∈ bondsIn (cube a n), slope u e ^ (6/5:ℝ) :=
    Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  refine (Real.sqrt_le_left (by positivity)).mp h |>.trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hE]
  norm_num

/-- The case with the sixth power on the left and the square on the right. -/
theorem sobolev_six (hn : 0 < n) (u : Site → ℝ) :
    (∑ x ∈ cube a n, |u x - mean (cube a n) u| ^ 6) ^ (1/6:ℝ) ≤
      27 * √(∑ e ∈ bondsIn (cube a n), slope u e ^ 2) := by
  have h := sobolev (p := 2) (by norm_num) (by norm_num) (a := a) hn u
  rw [show 3*(2:ℝ)/(3-2) = (6:ℕ) by norm_num, show (3-2:ℝ)/(3*2) = 1/6 by norm_num,
    show sobolevConst 2 = 27 by norm_num [sobolevConst], ← Real.sqrt_eq_rpow] at h
  simpa only [Real.rpow_natCast, Real.rpow_ofNat] using h

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
