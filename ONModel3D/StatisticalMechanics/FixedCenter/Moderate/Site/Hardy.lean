module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site.Sphere
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The weighted inequality for one coordinate of a uniform spin, moderate.md, section 4.
A continuously differentiable function which vanishes at zero is controlled in mean by its
derivative with the weight `(1 - y^2)^4`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site

open MeasureTheory

variable {N : ℕ+} {a c : Fin N}

/-- The derivative of `f(y)^2 / y` for a function which vanishes at zero. -/
theorem hasDerivAt_mul_dslope {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (y : ℝ) : HasDerivAt (fun y => f y * dslope f 0 y)
      (2 * f' y * dslope f 0 y - dslope f 0 y ^ 2) y := by
  have hz : dslope f 0 0 = f' 0 := by rw [dslope_same, (hd 0).deriv]
  have hy (y : ℝ) : f y = y * dslope f 0 y := by
    have h := sub_smul_dslope f 0 y
    simpa [h0] using h.symm
  have hg : ContinuousAt (dslope f 0) 0 :=
    continuousAt_dslope_same.mpr (hd 0).differentiableAt
  rcases eq_or_ne y 0 with rfl | hn
  · rw [hz, hasDerivAt_iff_tendsto_slope]
    have h1 : Filter.Tendsto (fun y => dslope f 0 y ^ 2) (nhdsWithin 0 {0}ᶜ) (nhds (f' 0 ^ 2)) := by
      have h := (hg.tendsto.pow 2).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hz] at h
    rw [show 2 * f' 0 * f' 0 - f' 0 ^ 2 = f' 0 ^ 2 by ring]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hn
    have hn : y ≠ 0 := hn
    rw [slope_def_field, h0, zero_mul, sub_zero, sub_zero, hy y]
    field_simp
  · have h1 : HasDerivAt (fun y => f y ^ 2 / y) ((2 * f y * f' y * y - f y ^ 2) / y ^ 2) y := by
      refine (((hd y).pow 2).div (hasDerivAt_id' y) hn).congr_deriv ?_
      simp
    refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [isOpen_ne.mem_nhds hn] with z hz
      have hz : z ≠ 0 := hz
      rw [hy z]
      field_simp
    · rw [hy y]
      field_simp

theorem spin_sq_le (t : Spin N) (k : Fin N) : t.val k ^ 2 ≤ 1 := by
  exact (Finset.single_le_sum (f := fun k => t.val k ^ 2) (fun k _ => sq_nonneg (t.val k))
    (Finset.mem_univ k)).trans_eq (sum_sq t)

/-- The weighted inequality of Hardy type. -/
theorem hardy (hac : a ≠ c) {f f' : ℝ → ℝ} (hd : ∀ y, HasDerivAt f (f' y) y)
    (hc : Continuous f') (h0 : f 0 = 0) :
    (∫ t, (1 - t.val c ^ 2) * |f (t.val c)| ∂sphereLaw N) ^ 2 ≤
      4 * ∫ t, (1 - t.val c ^ 2) ^ 4 * f' (t.val c) ^ 2 ∂sphereLaw N := by
  let g := dslope f 0
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun y => by
    rcases eq_or_ne y 0 with rfl | hn
    · exact continuousAt_dslope_same.mpr (hd 0).differentiableAt
    · exact (continuousAt_dslope_of_ne hn).mpr (hd y).continuousAt
  have hy (y : ℝ) : f y = y * g y := by
    have h := sub_smul_dslope f 0 y
    simpa [h0] using h.symm
  let ψ (y : ℝ) : ℝ := f y * g y * (1 - y ^ 2) ^ 2
  let ψ' (y : ℝ) : ℝ := (2 * f' y * g y - g y ^ 2) * (1 - y ^ 2) ^ 2 -
    4 * y ^ 2 * g y ^ 2 * (1 - y ^ 2)
  have hψ (y : ℝ) : HasDerivAt ψ (ψ' y) y := by
    have h1 : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y := by
      refine (((hasDerivAt_pow 2 y).const_sub 1).pow 2).congr_deriv ?_
      simp
      ring
    refine ((hasDerivAt_mul_dslope hd h0 y).mul h1).congr_deriv ?_
    simp only [ψ']
    rw [hy y]
    ring
  have hp : Continuous fun y : ℝ => 1 - y ^ 2 := continuous_const.sub (continuous_id.pow 2)
  have hψ' : Continuous ψ' := (((((continuous_const.mul hc).mul hg).sub (hg.pow 2)).mul
    (hp.pow 2))).sub (((continuous_const.mul (continuous_id.pow 2)).mul (hg.pow 2)).mul hp)
  have hi {F : ℝ → ℝ} (hF : Continuous F) :
      Integrable (fun t : Spin N => F (t.val c)) (sphereLaw N) :=
    sphere_integrable (hF.comp (continuous_spin c))
  have h1 := integral_share (N := N) hac hψ'
  rw [integral_parts hac hψ hψ', ← integral_const_mul] at h1
  have hN : (1 : ℝ) ≤ (N : ℕ) - 1 := by
    have h2 : 2 ≤ (N : ℕ) := by
      have h3 := a.isLt
      have h4 := c.isLt
      have h5 : a.val ≠ c.val := fun h => hac (Fin.ext h)
      omega
    have h3 : (2 : ℝ) ≤ (N : ℕ) := by exact_mod_cast h2
    linarith only [h3]
  let A := ∫ t : Spin N, (1 - t.val c ^ 2) ^ 2 * g (t.val c) ^ 2 ∂sphereLaw N
  let B := ∫ t : Spin N, (1 - t.val c ^ 2) ^ 4 * f' (t.val c) ^ 2 ∂sphereLaw N
  have ha := hi (F := fun y => (1 - y ^ 2) ^ 2 * g y ^ 2) ((hp.pow 2).mul (hg.pow 2))
  have hb := hi (F := fun y => (1 - y ^ 2) ^ 4 * f' y ^ 2) ((hp.pow 4).mul (hc.pow 2))
  have h2 : A ≤ 4 * B := by
    have hψc : Continuous ψ := (hf.mul hg).mul (hp.pow 2)
    have h3 : ∫ t : Spin N, ((1 - t.val c ^ 2) ^ 2 * g (t.val c) ^ 2 / 2 -
        2 * ((1 - t.val c ^ 2) ^ 4 * f' (t.val c) ^ 2)) ∂sphereLaw N ≤
        ∫ t : Spin N, (((N : ℕ) - 1 : ℝ) * (t.val c * ψ (t.val c)) -
          (1 - t.val c ^ 2) * ψ' (t.val c)) ∂sphereLaw N := by
      refine integral_mono ((ha.div_const 2).sub (hb.const_mul 2))
        (hi (F := fun y => ((N : ℕ) - 1 : ℝ) * (y * ψ y) - (1 - y ^ 2) * ψ' y)
          ((continuous_const.mul (continuous_id.mul hψc)).sub (hp.mul hψ'))) fun t => ?_
      let y := t.val c
      have hq : 0 ≤ 1 - y ^ 2 := sub_nonneg.mpr (spin_sq_le t c)
      have e1 : y * ψ y = y ^ 2 * g y ^ 2 * (1 - y ^ 2) ^ 2 := by
        simp only [ψ]
        rw [hy y]
        ring
      have e2 : 0 ≤ y ^ 2 * g y ^ 2 * (1 - y ^ 2) ^ 2 := by positivity
      have e3 := mul_le_mul_of_nonneg_right hN e2
      have e4 := mul_nonneg (sq_nonneg (1 - y ^ 2))
        (sq_nonneg (g y - 2 * ((1 - y ^ 2) * f' y)))
      change (1 - y ^ 2) ^ 2 * g y ^ 2 / 2 - 2 * ((1 - y ^ 2) ^ 4 * f' y ^ 2) ≤
        ((N : ℕ) - 1 : ℝ) * (y * ψ y) - (1 - y ^ 2) * ψ' y
      rw [e1]
      simp only [ψ']
      nlinarith only [e2, e3, e4]
    rw [integral_sub (ha.div_const 2) (hb.const_mul 2), integral_div, integral_const_mul,
      integral_sub (hi (F := fun y => ((N : ℕ) - 1 : ℝ) * (y * ψ y))
        (continuous_const.mul (continuous_id.mul hψc)))
        (hi (F := fun y => (1 - y ^ 2) * ψ' y) (hp.mul hψ')), h1, sub_self] at h3
    change A / 2 - 2 * B ≤ 0 at h3
    linarith only [h3]
  refine le_trans ?_ h2
  let G (t : Spin N) : ℝ := (1 - t.val c ^ 2) * |f (t.val c)|
  have hG : Continuous G := (hp.mul hf.abs).comp (continuous_spin c)
  have h3 : 0 ≤ ∫ t, (G t - ∫ q, G q ∂sphereLaw N) ^ 2 ∂sphereLaw N :=
    integral_nonneg fun t => sq_nonneg _
  let m := ∫ q, G q ∂sphereLaw N
  have h4 : ∫ t, (G t - m) ^ 2 ∂sphereLaw N = ∫ t, G t ^ 2 ∂sphereLaw N - m ^ 2 := by
    have e (t : Spin N) : (G t - m) ^ 2 = G t ^ 2 - (2 * m * G t - m ^ 2) := by ring
    have i1 : Integrable (fun t => G t ^ 2) (sphereLaw N) := sphere_integrable (hG.pow 2)
    have i2 : Integrable (fun t => 2 * m * G t) (sphereLaw N) :=
      (sphere_integrable hG).const_mul _
    have i3 : Integrable (fun t => 2 * m * G t - m ^ 2) (sphereLaw N) :=
      i2.sub (integrable_const _)
    simp only [e]
    rw [integral_sub i1 i3, integral_sub i2 (integrable_const _),
      integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]
    ring
  have h5 : ∫ t, G t ^ 2 ∂sphereLaw N ≤ A := by
    refine integral_mono (sphere_integrable (hG.pow 2)) ha fun t => ?_
    simp only [G, mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [hy, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (spin_sq_le t c)
  change m ^ 2 ≤ A
  change 0 ≤ ∫ t, (G t - m) ^ 2 ∂sphereLaw N at h3
  rw [h4] at h3
  linarith only [h3, h5]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Site
end
