module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path.Test
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Remainder.Smooth

/-! Approximation of convex tests by polynomials with increasing differences.
Integrate an upper approximation to the second derivative twice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path

open Set Polynomial

variable {A B δ : ℝ} {f g f' g' : ℝ → ℝ}

theorem monotone_derivative (h : ∀ x, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Icc A B, 0 ≤ f' x) : MonotoneOn f (Icc A B) := by
  have hd : Differentiable ℝ f := fun x => (h x).differentiableAt
  exact monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn
    hd.differentiableOn fun x hx => (h0 x (interior_subset hx)).trans_eq (h x).deriv.symm

theorem increasing_test (hf : ∀ x, HasDerivAt f (f' x) x)
    (hm : MonotoneOn f' (Icc (-B) B)) : Test B 2 f := by
  intro x y d hx hxy hd hy
  refine monotone_derivative (A := -B) (B := B - d) (f := fun z => f (z + d) - f z)
    (f' := fun z => f' (z + d) - f' z) (fun z => ?_) (fun z hz => ?_)
    ⟨hx, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
  · have h : HasDerivAt (fun z => z + d) 1 z := (hasDerivAt_id z).add_const d
    exact (((hf (z + d)).comp z h).fun_sub (hf z)).congr_deriv (by ring)
  · exact sub_nonneg.mpr (hm ⟨hz.1, by linarith [hz.2]⟩
      ⟨by linarith [hz.1], by linarith [hz.2]⟩ (by linarith))

theorem primitive_near (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : f 0 = g 0) (h : ∀ x ∈ Icc (-B) B, |f' x - g' x| ≤ δ) :
    ∀ x ∈ Icc (-B) B, |f x - g x| ≤ δ * B := by
  intro x hx
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (C := δ)
    (f := fun y => f y - g y) (f' := fun y => f' y - g' y) (s := Icc (-B) B)
    (fun y _ => ((hf y).fun_sub (hg y)).hasDerivWithinAt)
    (fun y hy => by rw [Real.norm_eq_abs]; exact h y hy) (convex_Icc _ _)
    (show (0 : ℝ) ∈ Icc (-B) B from ⟨by linarith, hB⟩) hx
  rw [h0, sub_self, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hx) hδ)

theorem primitive (p : ℝ[X]) (c : ℝ) :
    ∃ P : ℝ[X], P.eval 0 = c ∧ ∀ x : ℝ, HasDerivAt (fun y => P.eval y) (p.eval x) x := by
  obtain ⟨P, hP⟩ := Remainder.exists_primitive p
  refine ⟨P + C (c - P.eval 0), by simp, fun x => ?_⟩
  have h := (P + C (c - P.eval 0)).hasDerivAt x
  simpa only [derivative_add, derivative_C, add_zero, hP] using h

/-- Twice continuously differentiable convex tests are uniform limits of tests of order two. -/
theorem convex_approx (hB : 0 ≤ B) {f'' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x) (hc : Continuous f'') (h0 : ∀ x, 0 ≤ f'' x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], Test B 2 (fun x => P.eval x) ∧ ∀ x ∈ Icc (-B) B, |P.eval x - f x| ≤ ε := by
  set δ := ε / (2 * B ^ 2 + 1) with hδ
  have hd : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-B) B f'' hc.continuousOn δ hd
  obtain ⟨Q, hQ, hQ'⟩ := primitive (p + C δ) (f' 0)
  obtain ⟨P, hP, hP'⟩ := primitive Q (f 0)
  have h1 (x : ℝ) (hx : x ∈ Icc (-B) B) :
      0 ≤ (p + C δ).eval x ∧ |(p + C δ).eval x - f'' x| ≤ 2 * δ := by
    rw [eval_add, eval_C, abs_le]
    have := abs_lt.mp (hp x hx)
    exact ⟨by linarith [h0 x], by linarith, by linarith⟩
  refine ⟨P, increasing_test hP' (monotone_derivative hQ' fun x hx => (h1 x hx).1), ?_⟩
  have h2 := primitive_near hB (show 0 ≤ 2 * δ by positivity) hQ' hf' hQ fun x hx => (h1 x hx).2
  have h3 := primitive_near hB (show 0 ≤ 2 * δ * B by positivity) hP' hf hP h2
  intro x hx
  refine (h3 x hx).trans ?_
  calc 2 * δ * B * B ≤ δ * (2 * B ^ 2 + 1) := by linarith
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Both signs of the cosine test have the required curvature after adding a quadratic. -/
theorem cosine_approx (hB : 0 ≤ B) (t c : ℝ) (hc : |c| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ[X], Test B 2 (fun x => P.eval x) ∧ ∀ x ∈ Icc (-B) B,
      |P.eval x - (t ^ 2 / 2 * x ^ 2 + c * (1 - Real.cos (t * x)))| ≤ ε := by
  have ht (x : ℝ) : HasDerivAt (fun y => t * y) t x := by
    simpa using (hasDerivAt_id x).const_mul t
  refine convex_approx hB (f' := fun x => t ^ 2 * x + c * t * Real.sin (t * x))
    (f'' := fun x => t ^ 2 * (1 + c * Real.cos (t * x))) (fun x => ?_) (fun x => ?_)
    (by fun_prop) (fun x => ?_) hε
  · refine ((((hasDerivAt_pow 2 x).const_mul (t ^ 2 / 2)).fun_add
      (((ht x).cos.const_sub 1).const_mul c))).congr_deriv ?_
    push_cast
    ring
  · refine ((((hasDerivAt_id x).const_mul (t ^ 2)).fun_add
      ((ht x).sin.const_mul (c * t)))).congr_deriv ?_
    ring
  · have h1 : |c * Real.cos (t * x)| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul hc (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans (by norm_num)
    exact mul_nonneg (sq_nonneg _) (by linarith [(abs_le.mp h1).1])

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Path
end
