module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Cut

/-! For the translation error, compare the infrared estimate at scale n
to the smallest correlation in the box of radius 16n. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open Critical (slidingConstant slidingConstant_pos)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- If the scaled susceptibility is bounded below, a sufficiently large
fixed dilation leaves at least half of the mass outside the inner box. -/
private theorem dense (hν : IsFreeBoundaryState β ν) {c : ℝ} (hc : 0 < c)
    (hl : ∀ m : ℕ, 0 < m → c ≤ boxSum ν m / (m:ℝ)^2) :
    ∃ d : ℝ, 0 < d ∧ ∀ n : ℕ, 0 < n → ∀ x ∈ box (16*n), d ≤ n * twoPoint ν x := by
  let B := slidingConstant * boxSum ν 1
  have hB : 0 < B := mul_pos slidingConstant_pos (boxSum_pos hν _)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 48 (2 * B * 48^2 / c))
  have hk₁ : 48 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk.le
  have hk₀ : 0 < k := by omega
  have hk₂ := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hk.le)
  have hk₃ : 2 * B * 48^2 ≤ c * (k:ℝ)^2 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
    nlinarith only [hk₂,mul_nonneg hc.le (show 0 ≤ (k:ℝ)^2-k by nlinarith)]
  refine ⟨c / (54 * k),by positivity,fun n hn x hx => ?_⟩
  have hp : 0 < k*n := Nat.mul_pos hk₀ hn
  have ht := (le_div_iff₀ (by positivity)).mp (hl _ hp)
  have hm : boxSum ν (48*n) ≤ boxSum ν (k*n) / 2 := by
    refine (boxSum_quadratic hν (by positivity : 0 < 48*n)).trans ?_
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ ht
    push_cast
    change B * _ * _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right hk₃ (sq_nonneg (n:ℝ))]
  have ha : (1/54) * (boxSum ν (k*n) / (↑(k*n : ℕ) : ℝ)^3) ≤ twoPoint ν x :=
    (axial_lower_of_half hν hp (Nat.mul_le_mul_right n hk₁) hm).trans
      (Charge.twoPoint_axis_le hν ((Charge.Cube.l1_le hx).trans (by omega)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg n))
  calc
    _ = (n:ℝ) * (1 / 54 * ((c * (↑(k*n : ℕ) : ℝ)^2) / (↑(k*n : ℕ) : ℝ)^3)) := by
      rw [Nat.cast_mul]; field_simp
    _ ≤ _ := by gcongr

theorem small_density (hν : IsFreeBoundaryState β ν) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ box (16*n),
      boxSum ν n / (n:ℝ)^4 < ε * twoPoint ν x := by
  obtain ⟨C,hC,hcut⟩ := box_cut hν
  have hs := slidingConstant_pos
  let c := ε / (C * 289 * slidingConstant)
  have hc : 0 < c := by unfold c; positivity
  by_cases h : ∃ m : ℕ, 0 < m ∧ boxSum ν m / (m:ℝ)^2 < c
  · obtain ⟨m,hm,hl⟩ := h
    filter_upwards [eventually_ge_atTop m] with n hn
    intro x hx
    have h₁ : 0 < n := hm.trans_le hn
    have h₂ : (1 : ℝ) ≤ n := by exact_mod_cast h₁
    have h₃ := (boxSum_scale hν hm hn).trans_lt (mul_lt_mul_of_pos_left hl hs)
    have hu : 1 ≤ C * (289 * (n:ℝ)^2) * twoPoint ν x := by
      refine (hcut _ _ hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hC.le) (twoPoint_nonneg hν _))
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂) (Nat.cast_nonneg (α := ℝ) n)]
    calc
      _ = boxSum ν n / (n:ℝ)^2 / (n:ℝ)^2 := by rw [div_div,← pow_add]
      _ < slidingConstant * c / (n:ℝ)^2 := div_lt_div_of_pos_right h₃ (by positivity)
      _ ≤ _ := by
        unfold c
        field_simp
        linarith only [hu]
  push Not at h
  obtain ⟨d,hd,hl⟩ := dense hν hc h
  let B := slidingConstant * boxSum ν 1
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B / (ε*d)))] with n hn hnb
  intro x hx
  have hv := (div_lt_iff₀ (mul_pos he hd)).mp hnb
  calc
    _ ≤ B * (n:ℝ)^2 / (n:ℝ)^4 :=
      div_le_div_of_nonneg_right (boxSum_quadratic hν hn) (by positivity)
    _ < ε * (d / n) := by field_simp; linarith only [hv]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_iff₀' (by positivity)).mpr (hl n hn x hx)) he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
