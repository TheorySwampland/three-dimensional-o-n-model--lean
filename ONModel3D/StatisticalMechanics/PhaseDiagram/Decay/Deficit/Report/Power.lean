module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Garsia
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Scalar inequalities for powers with a real exponent, used for the one-step comparison in
the square function inequalities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report

theorem rpow_split {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) : x ^ r = x ^ (r-1) * x := by
  rw [← Real.rpow_add_one' hx (by linarith), sub_add_cancel]

theorem rpow_half {p x : ℝ} (hx : 0 ≤ x) : x ^ p = (x ^ 2) ^ (p/2) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_div_cancel₀ _ two_ne_zero]

/-- The second order bound of a power near one. -/
theorem one_add_rpow_le {r : ℝ} (hr : 1 ≤ r) : ∃ C > 0, ∀ u : ℝ, -1 ≤ u → u ≤ 5/4 →
    (1+u) ^ r ≤ 1 + r * u + C * u ^ 2 := by
  have hs : 0 ≤ r - 1 := by linarith
  refine ⟨r * ((r-1) * Real.exp ((r-1) * (5/4)) + r), by positivity, fun u h1 h2 => ?_⟩
  have h0 : 0 ≤ 1 + u := by linarith
  have h3 := young hr h0 zero_le_one
  rw [mul_one, Real.one_rpow, rpow_split hr h0] at h3
  have h4 : u * ((1+u) ^ (r-1) - 1) ≤ ((r-1) * Real.exp ((r-1) * (5/4)) + r) * u ^ 2 := by
    have h5 : 0 ≤ (r-1) * Real.exp ((r-1) * (5/4)) := by positivity
    rcases le_total 0 u with hu | hu
    · have h6 : (1+u) ^ (r-1) ≤ Real.exp ((r-1) * u) := by
        rw [mul_comm, Real.exp_mul]
        exact Real.rpow_le_rpow h0 (by linarith [Real.add_one_le_exp u]) hs
      have h7 : Real.exp ((r-1) * u) - 1 ≤ (r-1) * u * Real.exp ((r-1) * u) := by
        have h8 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-((r-1) * u)))
          (Real.exp_pos ((r-1) * u)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h8
        linarith
      have h9 : Real.exp ((r-1) * u) ≤ Real.exp ((r-1) * (5/4)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h2 hs)
      have h10 := mul_le_mul_of_nonneg_left h9 (mul_nonneg hs hu)
      have h11 : (1+u) ^ (r-1) - 1 ≤ (r-1) * u * Real.exp ((r-1) * (5/4)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h11 hu, mul_nonneg (zero_le_one.trans hr) (sq_nonneg u)]
    · have h6 := one_add_mul_self_le_rpow_one_add h1 hr
      have h7 : (1+u) ^ r ≤ (1+u) ^ (r-1) :=
        Real.rpow_le_rpow_of_exponent_ge' h0 (by linarith) hs (by linarith)
      have h8 : r * u ≤ (1+u) ^ (r-1) - 1 := by linarith
      nlinarith [mul_le_mul_of_nonpos_left h8 hu, mul_nonneg h5 (sq_nonneg u)]
  have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans hr)
  rw [rpow_split hr h0]
  linarith

/-- The second order bound of the power of a norm, in terms of the squares. -/
theorem sq_add_rpow_le {r : ℝ} (hr : 1 ≤ r) : ∃ C > 0, ∀ a b t : ℝ, 0 ≤ a → 0 ≤ b →
    |t| ≤ a * b → (a^2 + 2 * t + b^2) ^ r ≤
      (a^2) ^ r + 2 * r * ((a^2) ^ (r-1) * t) + C * ((a^2) ^ (r-1) * b^2 + (b^2) ^ r) := by
  obtain ⟨C, hC, h⟩ := one_add_rpow_le hr
  refine ⟨9 ^ r + 4 * r + 25/4 * C, by positivity, fun a b t ha hb ht => ?_⟩
  obtain ⟨ht1, ht2⟩ := abs_le.mp ht
  have h1 : 0 ≤ (a^2) ^ (r-1) := by positivity
  have h2 : 0 ≤ (b^2) ^ r := by positivity
  have h3 : 0 ≤ (9:ℝ) ^ r := by positivity
  have h4 : 0 ≤ (a^2) ^ (r-1) * b^2 := by positivity
  rcases le_or_gt a (2 * b) with hab | hab
  · have h5 : (a^2 + 2 * t + b^2) ^ r ≤ 9 ^ r * (b^2) ^ r := by
      rw [← Real.mul_rpow (by norm_num) (sq_nonneg b)]
      exact Real.rpow_le_rpow (by nlinarith [sq_nonneg (a-b)]) (by nlinarith) (by linarith)
    have h6 : 0 ≤ (a^2) ^ r := by positivity
    have h7 : (a^2) ^ (r-1) * (-t) ≤ (a^2) ^ (r-1) * (2 * b^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h1
    have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 2 * r)
    have h9 : 0 ≤ (9 ^ r + 25/4 * C) * ((a^2) ^ (r-1) * b^2) := by positivity
    have h10 : 0 ≤ (4 * r + 25/4 * C) * (b^2) ^ r := by positivity
    linarith
  · have ha0 : 0 < a := by linarith
    have ha2 : 0 < a^2 := by positivity
    have h5 : a^2 + 2 * t + b^2 = a^2 * (1 + (2 * t + b^2) / a^2) := by field_simp; ring
    have h6 : -1 ≤ (2 * t + b^2) / a^2 := by
      rw [le_div_iff₀ ha2]
      nlinarith [sq_nonneg (a-b)]
    have h7 : (2 * t + b^2) / a^2 ≤ 5/4 := by
      rw [div_le_iff₀ ha2]
      nlinarith
    have h8 : a^2 * ((2 * t + b^2) / a^2) ^ 2 ≤ 25/4 * b^2 := by
      have h9 : a^2 * ((2 * t + b^2) / a^2) ^ 2 = (2 * t + b^2) ^ 2 / a^2 := by field_simp
      rw [h9, div_le_iff₀ ha2]
      have h10 : |2 * t + b^2| ≤ 5/2 * (a * b) := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      have h11 := sq_le_sq' (abs_le.mp h10).1 (abs_le.mp h10).2
      nlinarith
    have h9 := mul_le_mul_of_nonneg_left (h _ h6 h7) (by positivity : 0 ≤ (a^2) ^ r)
    rw [← Real.mul_rpow ha2.le (by linarith), ← h5] at h9
    refine h9.trans ?_
    have h10 : (a^2) ^ r * (1 + r * ((2 * t + b^2) / a^2) + C * ((2 * t + b^2) / a^2) ^ 2) =
        (a^2) ^ r + r * ((a^2) ^ (r-1) * (2 * t + b^2)) +
          C * ((a^2) ^ (r-1) * (a^2 * ((2 * t + b^2) / a^2) ^ 2)) := by
      rw [rpow_split hr ha2.le]
      field_simp
    rw [h10]
    have h11 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 h1) hC.le
    have h12 : 0 ≤ (9 ^ r + 3 * r) * ((a^2) ^ (r-1) * b^2) := by positivity
    have h13 : 0 ≤ (9 ^ r + 4 * r + 25/4 * C) * (b^2) ^ r := by positivity
    linarith

/-- The step of the lower inequality at one record. -/
theorem square_step {r A N b m t : ℝ} (hr : 1 ≤ r) (hA : 0 ≤ A) (hb : b^2 ≤ 4 * m^2)
    (hN : 0 ≤ N + 2 * t + b^2) :
    (A + b^2) ^ r - r * ((A + b^2) ^ (r-1) * (N + 2 * t + b^2 + 4 * m^2)) ≤
      A ^ r - r * (A ^ (r-1) * (N + 4 * m^2)) - 2 * r * (A ^ (r-1) * t) := by
  have h0 : 0 ≤ A + b^2 := by positivity
  have h1 := young hr h0 hA
  have h2 : A ^ (r-1) ≤ (A + b^2) ^ (r-1) :=
    Real.rpow_le_rpow hA (by linarith [sq_nonneg b]) (by linarith)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (by linarith : 0 ≤ N + 2 * t + b^2 + (4 * m^2 - b^2))) (zero_le_one.trans hr)
  rw [rpow_split hr h0] at h1 ⊢
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report
end
