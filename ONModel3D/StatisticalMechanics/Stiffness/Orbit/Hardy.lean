module

public import ONModel3D.StatisticalMechanics.Stiffness.Definition
public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! An entire function that is bounded on the real axis and grows at most like
`exp (b x²)` in the real part `x` of its argument is constant,
continuity/orbit-score.md, section 1. The proof is the Phragmén-Lindelöf
principle in sectors whose angle increases to a right angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Complex Filter Set
open scoped Topology ComplexConjugate

/-- The bound in a sector with a compensating quadratic exponential. -/
theorem norm_le_sector {D : ℂ → ℂ} (hD : Differentiable ℂ D) {b C φ θ r : ℝ} (hb : 0 ≤ b)
    (hr : ∀ x : ℝ, ‖D x‖ ≤ C) (hg : ∀ z, ‖D z‖ ≤ C * Real.exp (b * z.re ^ 2))
    (hφ : φ ∈ Ioo 0 (Real.pi / 2)) (hθ : θ ∈ Icc 0 φ) :
    ‖D (exp (r + θ * I))‖ ≤
      C * Real.exp (b / 2 * (Real.cos φ / Real.sin φ) * (exp (r + θ * I) ^ 2).im) := by
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hr 0)
  set κ := b / 2 * (Real.cos φ / Real.sin φ) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  let f : ℂ → ℂ := fun ζ => D (exp ζ) * exp (I * κ * exp ζ ^ 2)
  have hf (ζ : ℂ) : ‖f ζ‖ = ‖D (exp ζ)‖ * Real.exp (-(κ * (exp ζ ^ 2).im)) := by
    simp only [f, norm_mul, norm_exp]
    congr 2
    simp [mul_re, mul_im]
  have hfd : Differentiable ℂ f := (hD.comp differentiable_exp).mul (by fun_prop)
  have hre (ζ : ℂ) : (exp ζ).re ^ 2 ≤ Real.exp (2 * |ζ.re|) := by
    rw [exp_re, mul_pow]
    calc Real.exp ζ.re ^ 2 * Real.cos ζ.im ^ 2 ≤ Real.exp ζ.re ^ 2 * 1 := by
          gcongr
          exact Real.cos_sq_le_one _
      _ = Real.exp (2 * ζ.re) := by rw [mul_one, ← Real.exp_natCast_mul]; norm_num
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [le_abs_self ζ.re])
  have him (ζ : ℂ) : -(exp ζ ^ 2).im ≤ Real.exp (2 * |ζ.re|) := by
    refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_pow, norm_exp, ← Real.exp_natCast_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith [le_abs_self ζ.re])
  have key : ‖f (r + θ * I)‖ ≤ C := by
    refine PhragmenLindelof.horizontal_strip (a := 0) (b := φ) hfd.diffContOnCl
      ⟨2, ?_, b + κ, ?_⟩ (fun ζ h => ?_) (fun ζ h => ?_) (by simpa using hθ.1) (by simpa using hθ.2)
    · rw [sub_zero, lt_div_iff₀ hφ.1]
      linarith [hφ.2]
    · refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun ζ => ?_)
      rw [hf, Real.norm_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_mul_of_nonneg_right (hg _) (Real.exp_nonneg _)).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      have h1 := mul_le_mul_of_nonneg_left (hre ζ) hb
      have h2 := mul_le_mul_of_nonneg_left (him ζ) hκ0
      linarith
    · have h0 : exp ζ = (Real.exp ζ.re : ℝ) := by
        conv_lhs => rw [← re_add_im ζ, h]
        simp
      rw [hf, h0, ← ofReal_pow, ofReal_im, mul_zero, neg_zero, Real.exp_zero, mul_one]
      exact hr _
    · rw [hf]
      refine (mul_le_mul_of_nonneg_right (hg _) (Real.exp_nonneg _)).trans (le_of_eq ?_)
      rw [mul_assoc, ← Real.exp_add]
      have h1 : b * (exp ζ).re ^ 2 + -(κ * (exp ζ ^ 2).im) = 0 := by
        rw [sq (exp ζ), mul_im, exp_re, exp_im, h, hκ]
        field_simp
        ring
      rw [h1, Real.exp_zero, mul_one]
  rw [hf] at key
  rwa [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at key

/-- The bound on the real axis persists in the open first quadrant. -/
theorem norm_le_quadrant {D : ℂ → ℂ} (hD : Differentiable ℂ D) {b C : ℝ} (hb : 0 ≤ b)
    (hr : ∀ x : ℝ, ‖D x‖ ≤ C) (hg : ∀ z, ‖D z‖ ≤ C * Real.exp (b * z.re ^ 2))
    {z : ℂ} (h1 : 0 < z.re) (h2 : 0 < z.im) : ‖D z‖ ≤ C := by
  have hz : z ≠ 0 := by rintro rfl; simp at h1
  have ha0 : 0 ≤ arg z := arg_nonneg_iff.mpr h2.le
  have ha1 : arg z < Real.pi / 2 :=
    lt_of_le_of_ne (arg_le_pi_div_two_iff.mpr (Or.inl h1.le)) fun h =>
      h1.ne' ((arg_eq_pi_div_two_iff.mp h).1)
  have he : exp ((Real.log ‖z‖ : ℝ) + (arg z : ℝ) * I) = z := by
    conv_rhs => rw [← exp_log hz]
    rfl
  have hlim : Tendsto (fun φ : ℝ => C * Real.exp (b / 2 * (Real.cos φ / Real.sin φ) * (z ^ 2).im))
      (𝓝[<] (Real.pi / 2)) (𝓝 C) := by
    have hc : ContinuousAt (fun φ : ℝ =>
        C * Real.exp (b / 2 * (Real.cos φ / Real.sin φ) * (z ^ 2).im)) (Real.pi / 2) := by
      have : Real.sin (Real.pi / 2) ≠ 0 := by simp
      fun_prop (disch := assumption)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (Real.pi / 2)))
    simpa using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (max_lt ha1 (by positivity : (0:ℝ) < Real.pi / 2))] with φ hφ
  have h := norm_le_sector (r := Real.log ‖z‖) (θ := arg z) hD hb hr hg
    ⟨(le_max_right _ _).trans_lt hφ.1, hφ.2⟩ ⟨ha0, ((le_max_left _ _).trans_lt hφ.1).le⟩
  rwa [he] at h

/-- The critical case of Hardy's theorem for entire functions. -/
theorem constant_of_hardy {D : ℂ → ℂ} (hD : Differentiable ℂ D) {b C : ℝ} (hb : 0 ≤ b)
    (hr : ∀ x : ℝ, ‖D x‖ ≤ C) (hg : ∀ z, ‖D z‖ ≤ C * Real.exp (b * z.re ^ 2)) (z w : ℂ) :
    D z = D w := by
  have hn : Differentiable ℂ fun z => D (-z) := hD.comp differentiable_neg
  have conjugate {E : ℂ → ℂ} (hE : Differentiable ℂ E) (h1 : ∀ x : ℝ, ‖E x‖ ≤ C)
      (h2 : ∀ z, ‖E z‖ ≤ C * Real.exp (b * z.re ^ 2)) {z : ℂ} (h3 : 0 < z.re) (h4 : z.im ≠ 0) :
      ‖E z‖ ≤ C := by
    rcases h4.lt_or_gt with h | h
    · have := norm_le_quadrant (D := conj ∘ E ∘ conj) (fun z => differentiableAt_conj_conj_iff.mpr (hE _)) hb
        (fun x => by simpa using h1 x) (fun z => by simpa using h2 (conj z))
        (z := conj z) (by simpa using h3) (by simpa using h)
      simpa using this
    · exact norm_le_quadrant hE hb h1 h2 h3 h
  have h (z : ℂ) : ‖D z‖ ≤ C := by
    rcases eq_or_ne z.im 0 with h0 | h0
    · have : z = (z.re : ℂ) := Complex.ext rfl (by simp [h0])
      rw [this]
      exact hr _
    rcases lt_trichotomy z.re 0 with h | h | h
    · have := conjugate hn (fun x => by simpa using hr (-x)) (fun z => by simpa using hg (-z))
        (z := -z) (by simpa using h) (by simpa using h0)
      simpa using this
    · simpa [h] using hg z
    · exact conjugate hD hr hg h h0
  exact hD.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.mpr
    ⟨C, by rintro _ ⟨x, rfl⟩; exact h x⟩) z w

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
