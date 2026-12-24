module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Definition
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Ward

/-! The two-point function across one edge is bounded below by the strength
of that edge alone. This is the only quantitative input of the local
transfer in uniform-phase-diagram/arm/lift.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift

open MeasureTheory PhaseDiagram
open Plane (charge)

theorem mul_exp_ge {s z : ℝ} (hs : 0 ≤ s) (hz : |z| ≤ 1) :
    z + s * Real.exp (-s) * z ^ 2 ≤ z * Real.exp (s * z) := by
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  rcases le_total 0 z with h | h
  · have h1 := Real.add_one_le_exp (s * z)
    have h2 := mul_le_mul_of_nonneg_left h1 h
    have h3 : s * Real.exp (-s) * z ^ 2 ≤ s * z ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs he1) (sq_nonneg _)
    linarith only [h2, h3]
  · have h1 := Real.add_one_le_exp (-(s * z))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (s * z)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    have h3 : Real.exp (-s) ≤ Real.exp (s * z) :=
      Real.exp_le_exp.mpr (by nlinarith only [hs, hz1])
    have h4 : s * -z * Real.exp (-s) ≤ s * -z * Real.exp (s * z) :=
      mul_le_mul_of_nonneg_left h3 (mul_nonneg hs (neg_nonneg.mpr h))
    have h5 : s * -z * Real.exp (-s) ≤ 1 - Real.exp (s * z) := by linarith only [h2, h4]
    have h6 := mul_le_mul_of_nonneg_left h5 (neg_nonneg.mpr h)
    linarith only [h6]

variable {I E : Type} [Fintype I] [Fintype E] {u v : E → I}

/-- The angle difference across an edge is uniform under the free law. -/
theorem integral_edge {i j : I} (hij : i ≠ j) :
    (∫ x : I → Circle, XY.re (x i / x j) ∂XY.product I) = 0 ∧
      (∫ x : I → Circle, XY.re (x i / x j) ^ 2 ∂XY.product I) = 1 / 2 := by
  classical
  let y (t : ℝ) : I → Circle := Pi.mulSingle i (Circle.exp t)
  have hy (t : ℝ) (x : I → Circle) : (y t * x) i / (y t * x) j = Circle.exp t * (x i / x j) := by
    simp only [y, Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hij.symm, one_mul,
      mul_div_assoc]
  have hc : Continuous fun x : I → Circle => x i / x j :=
    (continuous_apply i).div' (continuous_apply j)
  have hi (f : (I → Circle) → ℝ) (hf : Continuous f) : Integrable f (XY.product I) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  constructor
  · have h := integral_mul_left_eq_self (μ := XY.product I) (fun x => XY.re (x i / x j))
      (y Real.pi)
    simp only [hy] at h
    have he (z : Circle) : XY.re (Circle.exp Real.pi * z) = -XY.re z := by
      simp [XY.re, Circle.coe_exp, Complex.exp_pi_mul_I]
    simp only [he, integral_neg] at h
    linarith only [h]
  · have h := integral_mul_left_eq_self (μ := XY.product I) (fun x => XY.im (x i / x j) ^ 2)
      (y (Real.pi / 2))
    simp only [hy] at h
    have he (z : Circle) : XY.im (Circle.exp (Real.pi / 2) * z) = XY.re z := by
      rw [Plane.im_exp_mul, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]
    simp only [he] at h
    have hs (z : Circle) : XY.re z ^ 2 + XY.im z ^ 2 = 1 := by
      have := Circle.normSq_coe z
      rw [Complex.normSq_apply] at this
      simpa [XY.re, XY.im, sq] using this
    have ha : ∫ x : I → Circle, (XY.re (x i / x j) ^ 2 + XY.im (x i / x j) ^ 2) ∂XY.product I =
        (∫ x : I → Circle, XY.re (x i / x j) ^ 2 ∂XY.product I) +
          ∫ x : I → Circle, XY.im (x i / x j) ^ 2 ∂XY.product I :=
      integral_add (hi _ ((XY.continuous_re.comp hc).pow 2))
        (hi _ ((XY.continuous_im.comp hc).pow 2))
    simp only [hs, integral_const, probReal_univ, one_smul] at ha
    linarith only [ha, h]

/-- A single edge of strength `s` keeps its two-point function away from zero. -/
theorem edge_lower {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (e : E) (he : u e ≠ v e) {s : ℝ}
    (hs : 0 ≤ s) (hsA : s ≤ A (.inl e)) :
    s * Real.exp (-(2 * s)) / 2 ≤ XY.fourier (charge u v) A (charge u v (.inl e)) := by
  classical
  let q := charge u v
  let B : E ⊕ I → ℝ := Pi.single (.inl e) s
  have hB (k : E ⊕ I) : 0 ≤ B k := by
    by_cases hk : k = .inl e
    · subst hk
      simpa [B] using hs
    · simp [B, Pi.single_eq_of_ne hk]
  have hBA (k : E ⊕ I) : B k ≤ A k := by
    by_cases hk : k = .inl e
    · subst hk
      simpa [B] using hsA
    · simpa [B, Pi.single_eq_of_ne hk] using hA k
  have h := XY.comparison q hB hBA 1 (q (.inl e)) 1
  rw [XY.fourier_eq]
  refine le_trans ?_ h
  have hw (x : I → Circle) : XY.angleWeight q B 1 x = Real.exp (s * XY.re (x (u e) / x (v e))) := by
    rw [XY.angleWeight]
    congr 1
    rw [Finset.sum_eq_single (.inl e) (fun k _ hk => by simp [B, Pi.single_eq_of_ne hk])
      (fun hn => absurd (Finset.mem_univ _) hn)]
    simp [B, q]
  have hc : Continuous fun x : I → Circle => XY.re (x (u e) / x (v e)) :=
    XY.continuous_re.comp ((continuous_apply _).div' (continuous_apply _))
  have hi (f : (I → Circle) → ℝ) (hf : Continuous f) : Integrable f (XY.product I) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hb (z : Circle) : |XY.re z| ≤ 1 := by
    simpa [XY.re] using Complex.abs_re_le_norm (z : ℂ)
  have hz : XY.partition q B 1 ≤ Real.exp s := by
    rw [XY.partition]
    simp only [hw]
    refine (integral_mono (hi _ (continuous_const.mul hc).rexp) (integrable_const (Real.exp s))
      fun x => Real.exp_le_exp.mpr ?_).trans_eq (by simp)
    exact mul_le_of_le_one_right hs (abs_le.mp (hb _)).2
  have hn : s * Real.exp (-s) / 2 ≤ ∫ x, XY.realTest (q (.inl e)) 1 x * XY.angleWeight q B 1 x
      ∂XY.product I := by
    obtain ⟨h1, h2⟩ := integral_edge he
    have h3 : ∫ x : I → Circle, (XY.re (x (u e) / x (v e)) + s * Real.exp (-s) *
        XY.re (x (u e) / x (v e)) ^ 2) ∂XY.product I = s * Real.exp (-s) / 2 := by
      have ha := integral_add (hi _ hc)
        (hi (fun x => s * Real.exp (-s) * XY.re (x (u e) / x (v e)) ^ 2)
          (continuous_const.mul (hc.pow 2)))
      rw [ha, integral_const_mul, h1, h2]
      ring
    rw [← h3]
    refine integral_mono (hi _ (hc.add (continuous_const.mul (hc.pow 2))))
      (hi _ ((XY.realTest _ _).continuous.mul (XY.continuous_angleWeight _ _ _))) fun x => ?_
    dsimp only
    rw [hw]
    simpa [XY.realTest, q] using mul_exp_ge hs (hb (x (u e) / x (v e)))
  rw [XY.angleAverage, le_div_iff₀ (XY.partition_pos _ _ _)]
  refine le_trans ?_ hn
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
  have h4 : Real.exp (-(2 * s)) * Real.exp s = Real.exp (-s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h4]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift
end
