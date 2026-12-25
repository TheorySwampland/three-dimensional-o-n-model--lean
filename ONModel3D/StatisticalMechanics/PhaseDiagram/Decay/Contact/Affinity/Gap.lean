module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity.Signs

/-! The defect of the comparison of two fields when the ratio of the two squared norms is
not the prescribed one. It is controlled by the square of the residue, as in
dimer-hit/color-wick.md, lines 116–205. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity

open Finset FixedCenter.Large.Wick Stiffness.Predict
open scoped ComplexConjugate


/-- The error of a wrong ratio, for norms `a`, `b` and derivatives at most `G` times the norms. -/
theorem ratio_le {a b c x y P G : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hG : 0 ≤ G) (hP : 0 ≤ P)
    (hx : |x| ≤ a * G) (hy : |y| ≤ b * G) (h : b ^ 2 * x - a ^ 2 * y ≤ a * b * P) :
    c * x - c⁻¹ * y ≤ P + |c * a - b| * ((1 + c⁻¹) * G) := by
  have hi : 0 < c⁻¹ := inv_pos.mpr hc
  have e2 : |c⁻¹ * b - a| = c⁻¹ * |c * a - b| := by
    rw [show c⁻¹ * b - a = c⁻¹ * (b - c * a) by field_simp, abs_mul, abs_of_pos hi, abs_sub_comm]
  have hd : 0 ≤ |c * a - b| := abs_nonneg _
  rcases ha.eq_or_lt with rfl | ha
  · have hx0 : x = 0 := by simpa using hx
    have h1 : -y ≤ b * G := (neg_le_abs y).trans hy
    have h2 : c⁻¹ * -y ≤ c⁻¹ * (b * G) := mul_le_mul_of_nonneg_left h1 hi.le
    have h3 : |c * 0 - b| = b := by rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg hb]
    rw [hx0, h3]
    nlinarith [mul_nonneg hb hG]
  rcases hb.eq_or_lt with rfl | hb
  · have hy0 : y = 0 := by simpa using hy
    have h1 : c * x ≤ c * (a * G) := mul_le_mul_of_nonneg_left ((le_abs_self x).trans hx) hc.le
    have h3 : |c * a - 0| = c * a := by rw [sub_zero, abs_of_pos (mul_pos hc ha)]
    rw [hy0, h3]
    nlinarith [mul_nonneg (mul_nonneg (mul_pos hc ha).le hi.le) hG]
  · have h1 : b / a * x - a / b * y ≤ P := by
      have h2 : b / a * x - a / b * y = (b ^ 2 * x - a ^ 2 * y) / (a * b) := by field_simp
      rw [h2, div_le_iff₀ (mul_pos ha hb)]
      linarith
    have h3 : (c - b / a) * x ≤ |c * a - b| * G := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, show c - b / a = (c * a - b) / a by field_simp, abs_div, abs_of_pos ha]
      refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans (le_of_eq ?_)
      field_simp
    have h4 : -((c⁻¹ - a / b) * y) ≤ c⁻¹ * |c * a - b| * G := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, show c⁻¹ - a / b = (c⁻¹ * b - a) / b by field_simp, abs_div, abs_of_pos hb, e2]
      refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans (le_of_eq ?_)
      field_simp
    calc c * x - c⁻¹ * y = (b / a * x - a / b * y) + (c - b / a) * x + -((c⁻¹ - a / b) * y) := by ring
      _ ≤ P + |c * a - b| * G + c⁻¹ * |c * a - b| * G := by linarith
      _ = _ := by ring

/-- The error through the square of the residue. -/
theorem residue_error {a b c Z k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hk : 0 < k) :
    |c * a - b| * Z ≤ 1 / k ^ 3 * (c * a ^ 2 - c⁻¹ * b ^ 2) ^ 2 + k * (c ^ 2 + Z ^ 2) := by
  set d := |c * a - b|
  set R := c * a ^ 2 - c⁻¹ * b ^ 2
  have hd : 0 ≤ d := abs_nonneg _
  have h1 : d ^ 2 ≤ c * |R| := by
    have h2 : c * |R| = |c * a - b| * |c * a + b| := by
      rw [← abs_mul, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
      congr 1
      simp only [R]
      field_simp
      ring
    have h3 : d ≤ |c * a + b| := by
      rw [abs_of_nonneg (add_nonneg (mul_nonneg hc.le ha) hb)]
      exact abs_le.mpr ⟨by nlinarith [mul_nonneg hc.le ha], by linarith⟩
    rw [h2, sq]
    exact mul_le_mul_of_nonneg_left h3 hd
  have h4 : d * Z ≤ d ^ 2 / k + k * Z ^ 2 := by
    have : 0 ≤ (d - k * Z) ^ 2 / k + d * Z := by
      have h5 : (d - k * Z) ^ 2 / k + d * Z = d ^ 2 / k + k * Z ^ 2 - d * Z := by field_simp; ring
      rw [h5]
      have h6 : d ^ 2 / k + k * Z ^ 2 - d * Z = ((d - k * Z / 2) ^ 2 + 3 / 4 * (k * Z) ^ 2) / k := by
        field_simp; ring
      rw [h6]
      positivity
    have h5 : (d - k * Z) ^ 2 / k + d * Z = d ^ 2 / k + k * Z ^ 2 - d * Z := by field_simp; ring
    linarith
  have h7 : d ^ 2 / k ≤ 1 / k ^ 3 * R ^ 2 + k * c ^ 2 := by
    have h8 : c * |R| / k ≤ 1 / k ^ 3 * R ^ 2 + k * c ^ 2 := by
      have h9 : 1 / k ^ 3 * R ^ 2 + k * c ^ 2 - c * |R| / k =
          ((|R| - k ^ 2 * c / 2) ^ 2 + 3 / 4 * (k ^ 2 * c) ^ 2) / k ^ 3 := by
        rw [← sq_abs R]
        field_simp
        ring
      have : 0 ≤ ((|R| - k ^ 2 * c / 2) ^ 2 + 3 / 4 * (k ^ 2 * c) ^ 2) / k ^ 3 := by positivity
      linarith
    exact (div_le_div_of_nonneg_right h1 hk.le).trans h8
  linarith

variable {τ κ : Type} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

theorem abs_work_le {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} {u : τ → ℝ} {e : κ → ℝ} {G : ℝ}
    (hG : 0 ≤ G) (h : ∀ α, ‖change β D u e α‖ ≤ G) : |work β D u e| ≤ √(energy β D univ) * G := by
  refine (abs_avg_le _).trans ?_
  have h1 (α) : |(conj (value β D univ α) * change β D u e α).re| ≤ ‖value β D univ α‖ * G :=
    (Complex.abs_re_le_norm _).trans (by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (h α) (norm_nonneg _))
  refine (avg_mono h1).trans (avg_mul_le (Real.sqrt_nonneg _) hG ?_ ?_)
  · rw [Real.sq_sqrt (energy_nonneg β D univ)]
    exact le_rfl
  · exact le_of_eq (avg_const _)

omit [DecidableEq κ] in
theorem norm_change_le {β : τ → κ → ℂ} {D : τ → τ → κ → κ → ℂ} {u : τ → ℝ} {e : κ → ℝ} {B : ℝ}
    (hu : ∀ a, 0 ≤ u a) (h : ∀ T α, ‖value β D T α‖ ≤ B) (α : τ → κ → ℤˣ) :
    ‖change β D u e α‖ ≤ (∑ a, u a) * (∑ k, |e k|) * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h ∅ α)
  have hd (a : τ) : |dot e (sign (α a))| ≤ ∑ k, |e k| :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by rw [abs_mul, abs_sign, mul_one])
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu a)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hd a) (hu a)) (h _ _) (norm_nonneg _)
    (mul_nonneg (hu a) (sum_nonneg fun _ _ => abs_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Affinity
end
