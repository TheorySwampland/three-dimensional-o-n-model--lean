module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Exponent
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The scales of the alternating table for a small rotation. The side length
of the cubes lies between the powers three halves and two of the transverse
scale, center/frequency.md, lines 100–124. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {a s p ε t x y : ℝ}

/-- The exponent of the side length and the gap between the scales. -/
theorem exists_exponent (ha : 0 < a) (h : a < 4/1701) :
    ∃ p s : ℝ, 0 < s ∧ 0 < p ∧ p < 2/567 ∧ p = 3/2 * a + 6 * s ∧ 12 * s ≤ a := by
  let p := min (2 * a) ((3/2 * a + 2/567) / 2)
  have h1 : 3/2 * a < p := lt_min (by linarith) (by linarith)
  have h2 : p < 2/567 := (min_le_right _ _).trans_lt (by linarith)
  have h3 : p ≤ 2 * a := min_le_left _ _
  exact ⟨p,(p - 3/2 * a) / 6,by linarith,by linarith,h2,by ring,by linarith⟩

/-- The scale of the half periods of the square waves. -/
def half (a s t : ℝ) : ℕ := Angle.width (a + s) t

/-- The scale of the thickness of the layers. -/
def thick (a s t : ℝ) : ℕ := 8 * (half a s t * Angle.width s t)

theorem width_pos (h0 : 0 < t) : 0 < Angle.width x t :=
  Nat.ceil_pos.mpr (Real.rpow_pos_of_pos h0 _)

theorem half_pos' (h0 : 0 < t) : 0 < half a s t := width_pos h0

theorem half_le_thick (h0 : 0 < t) : 8 * half a s t ≤ thick a s t :=
  Nat.mul_le_mul_left 8 (Nat.le_mul_of_pos_right _ (width_pos h0))

theorem width_div_le (h0 : 0 < t) (h1 : t ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (Angle.width x t : ℝ) / Angle.width y t ≤ 2 * t^(y - x) := by
  obtain ⟨_,b2,_⟩ := Angle.width_bounds h0 h1 hx
  obtain ⟨c1,_,c3⟩ := Angle.width_bounds h0 h1 hy
  have h2 : 0 < t^(y - x) := Real.rpow_pos_of_pos h0 _
  rw [div_le_iff₀ (by linarith)]
  have he : t^(-x) = t^(y - x) * t^(-y) := by
    rw [← Real.rpow_add h0]
    congr 1
    ring
  rw [he] at b2
  have h3 := mul_le_mul_of_nonneg_left c1 h2.le
  linarith only [b2,h3]

theorem half_div_thick (h0 : 0 < t) (h1 : t ≤ 1) (hs : 0 ≤ s) :
    (half a s t : ℝ) / thick a s t ≤ t^s / 8 := by
  obtain ⟨c1,_,c3⟩ := Angle.width_bounds h0 h1 hs
  have hl : (0:ℝ) < half a s t := Nat.cast_pos.mpr (half_pos' h0)
  have hw : (0:ℝ) < Angle.width s t := by linarith
  have h2 : 0 < t^s := Real.rpow_pos_of_pos h0 _
  have he : t^s * t^(-s) = 1 := by rw [← Real.rpow_add h0,add_neg_cancel,Real.rpow_zero]
  have h3 := mul_le_mul_of_nonneg_left c1 h2.le
  rw [he] at h3
  rw [thick,div_le_div_iff₀ (by push_cast; positivity) (by norm_num)]
  push_cast
  have h4 := mul_le_mul_of_nonneg_left h3 hl.le
  linarith only [h4]

theorem log_half_le (h0 : 0 < t) (h1 : t ≤ 1) (ha : 0 ≤ a) (hs : 0 < s) :
    1 + Real.log (2 * half a s t) ≤ (4 + (a + s) / s) * t^(-s) := by
  obtain ⟨_,b2,b3⟩ := Angle.width_bounds h0 h1 (show 0 ≤ a + s by linarith)
  have hx : 0 < t^(-(a + s)) := Real.rpow_pos_of_pos h0 _
  have h2 : Real.log (2 * half a s t) ≤ Real.log (4 * t^(-(a + s))) := by
    refine Real.log_le_log ?_ ?_
    · unfold half
      linarith
    · unfold half
      linarith only [b2]
  rw [Real.log_mul (by norm_num) hx.ne',Real.log_rpow h0] at h2
  have h3 : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : -Real.log t ≤ t^(-s) / s := by
    have h5 := Real.log_le_rpow_div (inv_pos.mpr h0).le hs
    rwa [Real.log_inv,Real.inv_rpow h0.le,← Real.rpow_neg h0.le] at h5
  have h5 : 1 ≤ t^(-s) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 (by linarith)
  have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ a + s by linarith)
  have h7 : (a + s) * (t^(-s) / s) = (a + s) / s * t^(-s) := by ring
  rw [h7] at h6
  linarith only [h2,h3,h5,h6]

theorem width_add_one_le (h0 : 0 < t) (h1 : t ≤ 1) (hp : p ≤ 2 * (a + s)) {d : ℕ} (hd : 1 ≤ d)
    (hw : 2 * d ≤ Angle.width p t) : Angle.width p t - 2 * d + 1 ≤ half a s t^2 := by
  have h2 : (Angle.width p t : ℝ) < t^(-p) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg h0.le _)
  have h3 : t^(-p) ≤ (half a s t : ℝ)^2 := by
    calc t^(-p) ≤ t^(-(2 * (a + s))) := Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)
      _ = (t^(-(a + s)))^2 := by
        rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]
        congr 1
        push_cast
        ring
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg h0.le _) (Nat.le_ceil _) 2
  have h4 : (Angle.width p t : ℝ) < ((half a s t^2 + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [h2,h3]
  have h5 : Angle.width p t < half a s t^2 + 1 := by exact_mod_cast h4
  omega

/-- The weight of the prediction in one cube. -/
theorem trace_error (h0 : 0 < t) (h1 : t ≤ 1) (ha : 0 ≤ a) (hs : 0 < s)
    (hp : p = 3/2 * a + 6 * s) (hε : ε ≤ s) {C : ℝ} (hC : 0 ≤ C) :
    ((Angle.width p t : ℝ)^3)⁻¹ * (thick a s t * half a s t^2 *
      (1 + Real.log (2 * half a s t)) * (C * (Angle.width p t * t^(-ε)))) ≤
        128 * (4 + (a + s) / s) * C * t^s := by
  obtain ⟨m1,_,m3⟩ := Angle.width_bounds h0 h1 (show 0 ≤ p by linarith)
  obtain ⟨_,l2,l3⟩ := Angle.width_bounds h0 h1 (show 0 ≤ a + s by linarith)
  obtain ⟨_,k2,k3⟩ := Angle.width_bounds h0 h1 hs.le
  have hlog := log_half_le h0 h1 ha hs
  have pp (x : ℝ) : 0 < t^x := Real.rpow_pos_of_pos h0 x
  have pm (x y : ℝ) : t^x * t^y = t^(x + y) := (Real.rpow_add h0 x y).symm
  let m : ℝ := Angle.width p t
  let l : ℝ := Angle.width (a + s) t
  let k : ℝ := Angle.width s t
  have hm : 0 < m := by linarith
  have hl0 : 0 ≤ l := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hc : 0 ≤ 4 + (a + s) / s := by positivity
  have hΛ : 0 ≤ 1 + Real.log (2 * half a s t) := by
    have : (1:ℝ) ≤ 2 * half a s t := by unfold half; linarith
    linarith [Real.log_nonneg this]
  have e1 : (thick a s t : ℝ) * half a s t^2 = 8 * (l^3 * k) := by
    simp only [thick,half,l,k]
    push_cast
    ring
  have h2 : 8 * (l^3 * k) ≤ 128 * t^(-(3*a + 4*s)) := by
    calc 8 * (l^3 * k) ≤ 8 * ((2 * t^(-(a + s)))^3 * (2 * t^(-s))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul (pow_le_pow_left₀ hl0 l2 3) k2 hk0 (by have := pp (-(a+s)); positivity)
      _ = 128 * (t^(-(a + s)) * t^(-(a + s)) * t^(-(a + s)) * t^(-s)) := by ring
      _ = _ := by
          rw [pm,pm,pm]
          congr 2
          ring
  have h3 : (m^2)⁻¹ ≤ t^(2*p) := by
    have h4 : 1 ≤ t^p * m := by
      calc (1:ℝ) = t^p * t^(-p) := by rw [pm,add_neg_cancel,Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left m1 (pp p).le
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1:ℝ) ≤ (t^p * m)^2 := one_le_pow₀ h4
      _ = t^p * t^p * m^2 := by ring
      _ = t^(2*p) * m^2 := by rw [pm]; congr 2; ring
  have e2 : (m^3)⁻¹ * (thick a s t * half a s t^2 * (1 + Real.log (2 * half a s t)) *
      (C * (m * t^(-ε)))) = C * ((m^2)⁻¹ * t^(-ε) * (8 * (l^3 * k) *
        (1 + Real.log (2 * half a s t)))) := by
    rw [e1]
    field_simp
  change (m^3)⁻¹ * (thick a s t * half a s t^2 * (1 + Real.log (2 * half a s t)) *
      (C * (m * t^(-ε)))) ≤ _
  rw [e2]
  have h5 : 8 * (l^3 * k) * (1 + Real.log (2 * half a s t)) ≤
      128 * t^(-(3*a + 4*s)) * ((4 + (a + s) / s) * t^(-s)) :=
    mul_le_mul h2 hlog hΛ (by have := pp (-(3*a + 4*s)); positivity)
  have h6 : (m^2)⁻¹ * t^(-ε) ≤ t^(2*p) * t^(-ε) := mul_le_mul_of_nonneg_right h3 (pp _).le
  have h7 := mul_le_mul h6 h5 (by positivity) (by have := pp (2*p); have := pp (-ε); positivity)
  refine (mul_le_mul_of_nonneg_left h7 hC).trans ?_
  have e3 : C * (t^(2*p) * t^(-ε) * (128 * t^(-(3*a + 4*s)) * ((4 + (a + s) / s) * t^(-s)))) =
      128 * (4 + (a + s) / s) * C * (t^(2*p) * t^(-ε) * t^(-(3*a + 4*s)) * t^(-s)) := by ring
  rw [e3,pm,pm,pm]
  exact mul_le_mul_of_nonneg_left (Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)) (by positivity)

/-- The errors of the main term. -/
theorem main_error (h0 : 0 < t) (h1 : t ≤ 1) (ha : 0 ≤ a) (hs : 0 < s)
    (hp : p = 3/2 * a + 6 * s) :
    let q := Angle.width a t
    let m := Angle.width p t
    let l := half a s t
    let ρ : ℝ := 8 * (l / thick a s t) + 8 * (l / m)
    q * (24 / l + 8 / m) + (2 * Real.sqrt ρ + ρ) ≤ 91 * t^(s/2) := by
  intro q m l ρ
  have h2 : (q:ℝ) / l ≤ 2 * t^(a + s - a) := width_div_le h0 h1 ha (by linarith)
  have h3 : (q:ℝ) / m ≤ 2 * t^(p - a) := width_div_le h0 h1 ha (by linarith)
  have h4 : (l:ℝ) / m ≤ 2 * t^(p - (a + s)) := width_div_le h0 h1 (by linarith) (by linarith)
  have h5 : (l:ℝ) / thick a s t ≤ t^s / 8 := half_div_thick h0 h1 hs.le
  have b2 : t^(a + s - a) ≤ t^s := Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)
  have b3 : t^(p - a) ≤ t^s := Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)
  have b4 : t^(p - (a + s)) ≤ t^s := Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)
  have b5 : t^s ≤ t^(s/2) := Angle.rpow_le_rpow_of_le_one h0 h1 (by linarith)
  have hy : 0 < t^(s/2) := Real.rpow_pos_of_pos h0 _
  have hsq : t^s = (t^(s/2))^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul h0.le]
    congr 1
    push_cast
    ring
  have hρ : ρ ≤ 17 * t^s := by
    simp only [ρ]
    linarith only [h4,h5,b4]
  have hr : Real.sqrt ρ ≤ 5 * t^(s/2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,hρ.trans ?_⟩
    rw [hsq]
    nlinarith only [sq_nonneg (t^(s/2))]
  have he : (q:ℝ) * (24 / l + 8 / m) = 24 * (q / l) + 8 * (q / m) := by ring
  rw [he]
  linarith only [h2,h3,b2,b3,b5,hρ,hr]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
