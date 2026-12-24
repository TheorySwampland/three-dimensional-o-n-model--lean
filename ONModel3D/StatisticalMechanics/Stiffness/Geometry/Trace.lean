module

public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Slab
public import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Scaled

/-! The square mass of a function in a slab of a cube is at most its relative
thickness, plus one over the side, times the square of a weighted mean and the
scaled norm of the slopes, continuity/strip-tail.md equation (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry

open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

variable {a : Site} {n : ℕ} {p ε b : ℝ} {w : Site → ℝ}

/-- The constant of the slab inequality. -/
def traceConst (p b : ℝ) : ℝ :=
  4 * (sobolevConst p ^ 2 + 6 * sobolevConst p) + 8 * (1 + sobolevConst p ^ 2) / b^2

theorem slab_trace (hp : 3/2 ≤ p) (hp' : p < 3) (hn : 0 < n) (hε : 0 ≤ ε) (hb : 0 < b)
    (hw₀ : ∀ x ∈ cube a n, 0 ≤ w x) (hw₁ : ∀ x ∈ cube a n, w x ≤ 1)
    (hw : b ≤ mean (cube a n) w) (u : Site → ℝ) (i : Fin 3) (c : ℝ) :
    (∑ x ∈ slab a n i c (ε*n), u x ^ 2) / (n:ℝ)^3 ≤ traceConst p b * (ε + 1/n) *
      (mean (cube a n) (fun x => w x * u x) ^ 2 + scaled p a n u ^ 2) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : (0:ℝ) < (n:ℝ)^3 := by positivity
  have hQ := cube_nonempty a hn
  let m := mean (cube a n) u
  let C := sobolevConst p
  let G := scaled p a n u
  let A := mean (cube a n) fun x => w x * u x
  let S := slab a n i c (ε*n)
  have hC : 0 < C := sobolevConst_pos (by linarith) hp'
  have hG : 0 ≤ G := scaled_nonneg p a n u
  have h₃ : 0 < 3 - p := by linarith
  have hεn : 0 ≤ ε * n := mul_nonneg hε hn'.le
  have hv₁ : mean (cube a n) (fun x => |u x - m|) ≤ C * G := by
    simpa using centred_norm (a := a) (by linarith : 1 ≤ p) hp' hn u (q := 1) one_pos
      ((le_div_iff₀ h₃).mpr (by linarith))
  have hv₂ : mean (cube a n) (fun x => (u x - m)^2) ≤ C^2 * G^2 := by
    have h := centred_norm (a := a) (by linarith : 1 ≤ p) hp' hn u (q := 2) two_pos
      ((le_div_iff₀ h₃).mpr (by linarith))
    simp only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at h
    rw [← mul_pow]
    exact (Real.sqrt_le_left (mul_nonneg hC.le hG)).mp h
  have hs : (∑ x ∈ S, (u x - m)^2) / (n:ℝ)^3 ≤ (2*ε + 1/n) * ((C^2 + 6*C) * G^2) := by
    have h := slab_le (a := a) (i := i) hn (f := fun x => (u x - m)^2) (fun x => sq_nonneg _) hεn c
    have h₁ := square_slope (a := a) hp hp' hn u
    rw [mean, cube_card_real] at hv₂
    calc _ = (n * ∑ x ∈ S, (u x - m)^2) / n / (n:ℝ)^3 := by field_simp
      _ ≤ ((2*(ε*n)+1) * (∑ x ∈ cube a n, (u x - m)^2 + n * ∑ e ∈ bondsIn (cube a n),
          slope (fun x => (u x - m)^2) e)) / n / (n:ℝ)^3 := by gcongr
      _ = (2*ε + 1/n) * ((∑ x ∈ cube a n, (u x - m)^2) / (n:ℝ)^3 + n * (∑ e ∈ bondsIn (cube a n),
          slope (fun x => (u x - m)^2) e) / (n:ℝ)^3) := by field_simp
      _ ≤ (2*ε + 1/n) * (C^2 * G^2 + 6 * C * G^2) := by gcongr
      _ = _ := by ring
  have hm : b^2 * m^2 ≤ 2 * (A^2 + C^2 * G^2) := by
    have hwm : |mean (cube a n) w * m - A| ≤ C * G := by
      have he : mean (cube a n) w * m - A = mean (cube a n) fun x => -(w x * (u x - m)) := by
        have h : (fun x => -(w x * (u x - m))) = fun x => m * w x + -1 * (w x * u x) := by
          funext x; ring
        rw [h, mean_add, mean_const_mul, mean_const_mul]
        ring
      rw [he]
      refine (abs_mean_le _ _).trans ((mean_mono fun x hx => ?_).trans hv₁)
      rw [abs_neg, abs_mul, abs_of_nonneg (hw₀ x hx)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ x hx)
    have h₁ : b * |m| ≤ |A| + C * G := by
      have h := abs_add_le (mean (cube a n) w * m - A) A
      rw [sub_add_cancel, abs_mul, abs_of_nonneg (hb.le.trans hw)] at h
      have := mul_le_mul_of_nonneg_right hw (abs_nonneg m)
      linarith
    have h₂ := pow_le_pow_left₀ (mul_nonneg hb.le (abs_nonneg m)) h₁ 2
    rw [mul_pow, sq_abs] at h₂
    have h₃ := sq_abs A
    nlinarith [sq_nonneg (|A| - C*G)]
  have hcard : (S.card : ℝ) / (n:ℝ)^3 ≤ 2*ε + 1/n := by
    have h := slab_card (a := a) (i := i) hn hεn c
    refine (div_le_div_of_nonneg_right h hc.le).trans_eq ?_
    field_simp
  have hm' : m^2 ≤ 2 * (A^2 + C^2 * G^2) / b^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hsum : (∑ x ∈ S, u x ^ 2) / (n:ℝ)^3 ≤
      2 * ((∑ x ∈ S, (u x - m)^2) / (n:ℝ)^3) + 2 * ((S.card : ℝ) / (n:ℝ)^3 * m^2) := by
    rw [mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    calc _ ≤ ∑ x ∈ S, (2 * (u x - m)^2 + 2 * m^2) := Finset.sum_le_sum fun x _ => by
          nlinarith [sq_nonneg (u x - 2*m)]
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
  have hθ : 0 ≤ 2*ε + 1/n := by positivity
  have h₁ : (S.card : ℝ) / (n:ℝ)^3 * m^2 ≤ (2*ε + 1/n) * (2 * (A^2 + C^2 * G^2) / b^2) :=
    mul_le_mul hcard hm' (sq_nonneg m) hθ
  change _ ≤ (4 * (C^2 + 6*C) + 8 * (1 + C^2) / b^2) * (ε + 1/n) * (A^2 + G^2)
  have hB : 0 ≤ (C^2 + 6*C) * G^2 + 2 * (A^2 + C^2 * G^2) / b^2 := by positivity
  calc _ ≤ 2 * ((2*ε + 1/n) * ((C^2 + 6*C) * G^2)) +
        2 * ((2*ε + 1/n) * (2 * (A^2 + C^2 * G^2) / b^2)) := by linarith
    _ = 2 * (2*ε + 1/n) * ((C^2 + 6*C) * G^2 + 2 * (A^2 + C^2 * G^2) / b^2) := by ring
    _ ≤ 2 * (2 * (ε + 1/n)) * ((C^2 + 6*C) * G^2 + 2 * (A^2 + C^2 * G^2) / b^2) := by
        have : 0 ≤ 1/(n:ℝ) := by positivity
        gcongr
        linarith
    _ ≤ 2 * (2 * (ε + 1/n)) * ((C^2 + 6*C) * (A^2 + G^2) +
        2 * ((1 + C^2) * (A^2 + G^2)) / b^2) := by
        gcongr
        · nlinarith [sq_nonneg A]
        · nlinarith [sq_nonneg A, sq_nonneg G, mul_nonneg (sq_nonneg C) (sq_nonneg A)]
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Geometry
end
