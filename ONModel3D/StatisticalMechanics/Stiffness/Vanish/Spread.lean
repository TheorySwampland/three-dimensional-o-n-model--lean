module

public import ONModel3D.StatisticalMechanics.Stiffness.Vanish.Average
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The packet has mean squared distance at most of order `1/n²` from its
center. The average of a bounded function is therefore close to its value at
the center when the function varies little near the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

open MeasureTheory Ward

theorem sq_le_cos {s : ℝ} (hs : |s| ≤ Real.pi + 1) : s ^ 2 ≤ 25 * (1 - Real.cos s) := by
  have h₁ := Real.pi_gt_d2
  have h₂ := Real.pi_lt_d2
  have hp : 0 < Real.pi := Real.pi_pos
  have hq : (1 : ℝ) / 5 ≤ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hb {x : ℝ} (hx : |x| ≤ Real.pi) : 1 / 5 * x ^ 2 ≤ 1 - Real.cos x := by
    have := Real.cos_le_one_sub_mul_cos_sq hx
    have := mul_le_mul_of_nonneg_right hq (sq_nonneg x)
    linarith
  rcases le_total |s| Real.pi with h | h
  · have := hb h
    nlinarith [sq_nonneg s]
  · have hc := hb (x := 2 * Real.pi - |s|) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [Real.cos_two_pi_sub, Real.cos_abs] at hc
    rw [← sq_abs]
    nlinarith

variable {n : ℕ} {a : Site → ℝ} {k : Momentum} {F : Momentum → ℂ}

theorem integrableOn_density_mul {g : Momentum → ℝ} (hg : Continuous g) :
    IntegrableOn (fun l => density n a k l * g l) zone :=
  (continuous_density.mul hg).continuousOn.integrableOn_compact isCompact_zone

theorem integral_density (ha : IsWeight n a) :
    (∫ l in zone, density n a k l) = (2 * Real.pi) ^ 3 := by
  have h := average_one (k := k) ha
  rw [average, div_eq_one_iff_eq period_ne_zero] at h
  simp only [mul_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem integral_density_cos (ha : IsWeight n a) (i : Fin 3) :
    (∫ l in zone, density n a k l * (1 - Real.cos (l i - k i))) ≤
      (2 * Real.pi) ^ 3 * (5 / (n : ℝ) ^ 2) := by
  have h := average_wave (k := k) ha i
  rw [average, div_eq_iff period_ne_zero] at h
  have hc : Continuous fun l => wave (Pi.single i 1) (l - k) :=
    (continuous_wave _).comp (continuous_id.sub continuous_const)
  have hi := Complex.reCLM.integral_comp_comm
    (integrableOn_density (n := n) (a := a) (k := k) (integrableOn_continuous hc))
  have he (l : Momentum) : Complex.reCLM ((density n a k l : ℂ) *
      wave (Pi.single i 1) (l - k)) = density n a k l * Real.cos (l i - k i) := by
    rw [Complex.reCLM_apply, Complex.re_ofReal_mul, wave_single_re, Pi.sub_apply]
  simp only [he] at hi
  rw [h, Complex.reCLM_apply,
    show (2 * (Real.pi : ℂ)) ^ 3 = ((2 * Real.pi) ^ 3 : ℝ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re] at hi
  simp only [mul_sub, mul_one]
  have hs := integral_sub (integrableOn_density_mul (n := n) (a := a) (k := k) continuous_const)
    (integrableOn_density_mul (n := n) (a := a) (k := k)
      (show Continuous fun l : Momentum => Real.cos (l i - k i) by fun_prop))
    (f := fun l => density n a k l * 1)
  simp only [mul_one] at hs
  rw [hs, integral_density ha, hi]
  have := mul_le_mul_of_nonneg_left (ha.overlap i)
    (show 0 ≤ (2 * Real.pi) ^ 3 by positivity)
  linarith

/-- The average is close to the value at the center. -/
theorem norm_average_sub_le (ha : IsWeight n a) (hF : IntegrableOn F zone) {C ε ρ : ℝ}
    (hC : ∀ l ∈ zone, l ≠ 0 → ‖F l‖ ≤ C) (hε : 0 ≤ ε) (hρ : 0 < ρ) (h₀ : k ≠ 0)
    (hk : ∀ i, |k i| ≤ 1)
    (h : ∀ l, momentumSq (l - k) ≤ ρ → ‖F l - F k‖ ≤ ε) :
    ‖average n a k F - F k‖ ≤ ε + 750 * C / (ρ * (n : ℝ) ^ 2) := by
  have hz : k ∈ zone := by
    have hp := Real.two_le_pi
    constructor <;> intro i <;> have := abs_le.mp (hk i) <;> dsimp <;> linarith
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC k hz h₀)
  let g (l : Momentum) : ℝ := ε + 50 * C / ρ * ∑ i, (1 - Real.cos (l i - k i))
  have hs (l : Momentum) (hl : l ∈ zone) (hl₀ : l ≠ 0) : ‖F l - F k‖ ≤ g l := by
    have hn : 0 ≤ ∑ i, (1 - Real.cos (l i - k i)) :=
      Finset.sum_nonneg fun i _ => sub_nonneg.mpr (Real.cos_le_one _)
    rcases le_or_gt (momentumSq (l - k)) ρ with hr | hr
    · exact (h l hr).trans (le_add_of_nonneg_right (by positivity))
    · have hq : momentumSq (l - k) ≤ 25 * ∑ i, (1 - Real.cos (l i - k i)) := by
        rw [momentumSq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => sq_le_cos ?_
        exact (abs_sub _ _).trans (add_le_add (abs_le.mpr ⟨hl.1 i, hl.2 i⟩) (hk i))
      have hd : ‖F l - F k‖ ≤ 2 * C :=
        (norm_sub_le _ _).trans (by linarith [hC l hl hl₀, hC k hz h₀])
      refine hd.trans (le_add_of_nonneg_of_le hε ?_)
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
      nlinarith
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hi : (∫ l in zone, density n a k l * g l) ≤
      (2 * Real.pi) ^ 3 * (ε + 750 * C / (ρ * (n : ℝ) ^ 2)) := by
    have he (l : Momentum) : density n a k l * g l = ε * density n a k l +
        50 * C / ρ * ∑ i, density n a k l * (1 - Real.cos (l i - k i)) := by
      rw [← Finset.mul_sum]
      ring
    have hj (i : Fin 3) : IntegrableOn (fun l => density n a k l *
        (1 - Real.cos (l i - k i))) zone := integrableOn_density_mul (by fun_prop)
    have hm : IntegrableOn (density n a k) zone :=
      continuous_density.continuousOn.integrableOn_compact isCompact_zone
    simp only [he]
    rw [integral_add (hm.const_mul ε) ((integrable_finsetSum _ fun i _ => hj i).const_mul _),
      integral_const_mul, integral_const_mul, integral_finsetSum _ fun i _ => hj i,
      integral_density ha]
    have hb := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      integral_density_cos (k := k) ha i) (show 0 ≤ 50 * C / ρ by positivity)
    refine (add_le_add_right hb _).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hd : average n a k F - F k =
      (∫ l in zone, (density n a k l : ℂ) * (F l - F k)) / (2 * (Real.pi : ℂ)) ^ 3 := by
    have ho := average_one (k := k) ha
    rw [average] at ho
    simp only [mul_sub]
    rw [integral_sub (integrableOn_density hF)
      (integrableOn_density (integrableOn_continuous continuous_const)), sub_div, average]
    congr 1
    simp only [mul_one] at ho
    rw [integral_mul_const, mul_comm, mul_div_assoc, ho, mul_one]
  have hp : ‖(2 * (Real.pi : ℂ)) ^ 3‖ = (2 * Real.pi) ^ 3 := by
    rw [norm_pow, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  rw [hd, norm_div, hp, div_le_iff₀ (by positivity), mul_comm _ ((2 * Real.pi) ^ 3)]
  refine le_trans ?_ hi
  refine norm_integral_le_of_norm_le (integrableOn_density_mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_zone,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : Momentum))] with l hl hl₀
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (density_nonneg l)]
  exact mul_le_mul_of_nonneg_left (hs l hl hl₀) (density_nonneg l)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
