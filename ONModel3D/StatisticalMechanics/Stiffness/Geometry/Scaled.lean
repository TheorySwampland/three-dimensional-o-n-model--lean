module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Sobolev
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Mean
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Holder

/-! The scaled norm of the slopes in a cube bounds every lower norm of the centred
function and the total slope of its square, continuity/strip-tail.md section 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {p : ℝ}

/-- The normalized `p`-norm of the slopes in units of the side of the cube. -/
def scaled (p : ℝ) (a : Site) (n : ℕ) (u : Site → ℝ) : ℝ :=
  ((∑ e ∈ bondsIn (cube a n), (n * slope u e) ^ p) / (n:ℝ)^3) ^ (1/p)

theorem scaled_eq (hp : 0 < p) (a : Site) (n : ℕ) (u : Site → ℝ) :
    scaled p a n u = n * ((∑ e ∈ bondsIn (cube a n), slope u e ^ p) / (n:ℝ)^3) ^ (1/p) := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hE : 0 ≤ (∑ e ∈ bondsIn (cube a n), slope u e ^ p) / (n:ℝ)^3 :=
    div_nonneg (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _) (by positivity)
  simp only [scaled, Real.mul_rpow hn (slope_nonneg u _)]
  rw [← Finset.mul_sum, mul_div_assoc, Real.mul_rpow (Real.rpow_nonneg hn _) hE,
    ← Real.rpow_mul hn, mul_one_div_cancel hp.ne', Real.rpow_one]

theorem scaled_nonneg (p : ℝ) (a : Site) (n : ℕ) (u : Site → ℝ) : 0 ≤ scaled p a n u :=
  Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg fun e _ => Real.rpow_nonneg
    (mul_nonneg (Nat.cast_nonneg n) (slope_nonneg u e)) _) (by positivity)) _

/-- Every power up to the Sobolev exponent of the centred function. -/
theorem centred_norm (hp : 1 ≤ p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) {q : ℝ} (hq : 0 < q)
    (hqr : q ≤ 3*p/(3-p)) :
    (mean (cube a n) fun x => |u x - mean (cube a n) u| ^ q) ^ (1/q) ≤
      sobolevConst p * scaled p a n u := by
  refine (power_mean (cube_nonempty a hn) (fun x _ => abs_nonneg _) hq hqr).trans ?_
  rw [one_div, (sobolev_exponent hp hp').1, scaled_eq (by linarith)]
  exact sobolev_mean hp hp' hn u

/-- The slopes of the square of the centred function. -/
theorem square_slope (hp : 3/2 ≤ p) (hp' : p < 3) (hn : 0 < n) (u : Site → ℝ) :
    n * (∑ e ∈ bondsIn (cube a n), slope (fun x => (u x - mean (cube a n) u)^2) e) / (n:ℝ)^3 ≤
      6 * sobolevConst p * scaled p a n u ^ 2 := by
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have hp₀ : 0 < p := by linarith
  have h₁ : 0 < p - 1 := by linarith
  have hα : 0 < 1 - 1/p := sub_pos.mpr ((div_lt_one hp₀).mpr (by linarith))
  let v (x : Site) : ℝ := |u x - mean (cube a n) u|
  have hv (x : Site) : 0 ≤ v x := abs_nonneg _
  let q := p/(p-1)
  have hq : 0 < q := div_pos hp₀ h₁
  have hqα : 1/q = 1 - 1/p := by simp only [q]; field_simp
  let X := ∑ x ∈ cube a n, v x ^ q
  let E := ∑ e ∈ bondsIn (cube a n), slope u e ^ p
  have hX : 0 ≤ X := Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hv x) _
  have hE : 0 ≤ E := Finset.sum_nonneg fun e _ => Real.rpow_nonneg (slope_nonneg u e) _
  have h₀ (F : LatticeBond → ℝ) (hF : ∀ e, 0 ≤ F e)
      (hb : ∑ e ∈ bondsIn (cube a n), F e ^ q ≤ 3 * X) :
      ∑ e ∈ bondsIn (cube a n), F e * slope u e ≤ 3 * (X ^ (1/q) * E ^ (1/p)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((holder_split
      (one_div_pos.mpr hq) (one_div_pos.mpr hp₀) (by rw [hqα]; ring)
      (fun e _ => Real.rpow_nonneg (hF e) q)
      fun e _ => Real.rpow_nonneg (slope_nonneg u e) p).trans ?_)
    · rw [← Real.rpow_mul (hF e), ← Real.rpow_mul (slope_nonneg u e), mul_one_div_cancel hp₀.ne',
        mul_one_div_cancel hq.ne', Real.rpow_one, Real.rpow_one]
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hE _)
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (hF e) _) hb
        (one_div_pos.mpr hq).le).trans ?_
      rw [Real.mul_rpow (by norm_num) hX]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hX _)
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (z := 1) ?_).trans_eq
        (Real.rpow_one 3)
      rw [hqα]
      linarith [one_div_pos.mpr hp₀]
  have hs (e : LatticeBond) : slope (fun x => (u x - mean (cube a n) u)^2) e ≤
      v e.1 * slope u e + v (target e) * slope u e := by
    have he : (u (target e) - mean (cube a n) u)^2 - (u e.1 - mean (cube a n) u)^2 =
        ((u e.1 - mean (cube a n) u) + (u (target e) - mean (cube a n) u)) *
          (u (target e) - u e.1) := by ring
    rw [slope, he, abs_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)
  have hS : ∑ e ∈ bondsIn (cube a n), slope (fun x => (u x - mean (cube a n) u)^2) e ≤
      6 * (X ^ (1/q) * E ^ (1/p)) := by
    refine (Finset.sum_le_sum fun e _ => hs e).trans ?_
    rw [Finset.sum_add_distrib]
    have t₁ := h₀ (fun e => v e.1) (fun e => hv _)
      (sum_bondsIn_fst fun x => Real.rpow_nonneg (hv x) _)
    have t₂ := h₀ (fun e => v (target e)) (fun e => hv _)
      (sum_bondsIn_snd fun x => Real.rpow_nonneg (hv x) _)
    linarith
  have hN : (X / (n:ℝ)^3) ^ (1/q) ≤ sobolevConst p * scaled p a n u := by
    have := centred_norm (a := a) (by linarith : 1 ≤ p) hp' hn u hq (by
      rw [div_le_div_iff₀ h₁ (by linarith)]
      nlinarith)
    rwa [mean, cube_card_real] at this
  have he : (n:ℝ) * (6 * (X ^ (1/q) * E ^ (1/p))) / (n:ℝ)^3 =
      6 * ((X / (n:ℝ)^3) ^ (1/q) * scaled p a n u) := by
    rw [scaled_eq hp₀, Real.div_rpow hX hc.le, Real.div_rpow hE hc.le]
    have : ((n:ℝ)^3) ^ (1/q) * ((n:ℝ)^3) ^ (1/p) = (n:ℝ)^3 := by
      rw [← Real.rpow_add hc, hqα, sub_add_cancel, Real.rpow_one]
    have h₁ := (Real.rpow_pos_of_pos hc (1/q)).ne'
    have h₂ := (Real.rpow_pos_of_pos hc (1/p)).ne'
    nth_rewrite 1 [← this]
    field_simp
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg n))
    hc.le).trans (he.trans_le ?_)
  have := mul_le_mul_of_nonneg_right hN (scaled_nonneg p a n u)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
