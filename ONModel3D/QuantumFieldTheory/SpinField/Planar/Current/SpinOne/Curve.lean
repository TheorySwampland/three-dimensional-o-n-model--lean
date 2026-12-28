module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Isotropy

/-!
# Antiperiodic stationary curves

Let the inner products along a curve depend only on the difference of
the two parameters, and let half a period reverse the sign. The speed is
at least the norm. When the two nearly agree, the correlation along the
curve is nearly the cosine of the angle.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Real Filter Stress.Shear.Angle
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : ℝ → E}

/-- The endpoints of half a period are antipodal on a sphere. -/
theorem norm_le_speed (hs : Stationary f) (ha : ∀ t, f (t + π) = -f t) {v : E}
    (hd : HasDerivAt f v 0) : ‖f 0‖ ≤ ‖v‖ := by
  have hs' : Stationary (fun t => f (2 * t)) := by
    intro s t u
    have h := hs (2 * s) (2 * t) (2 * u)
    simpa only [mul_add] using h
  have hp : f (2 * π) = f (2 * 0) := by
    rw [two_mul, ha, ← zero_add π, ha, neg_neg, mul_zero]
  have hd' : HasDerivAt (fun t => f (2 * t)) ((2 : ℝ) • v) 0 := by
    have hm : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 2
    have h' : HasDerivAt f v ((fun t : ℝ => 2 * t) 0) := by
      simpa only [mul_zero] using hd
    exact h'.scomp 0 hm
  have hq := quarter hs' hp hd'
  have hm : f (2 * (π / 2)) = -f 0 := by
    rw [show 2 * (π / 2) = 0 + π by ring, ha]
  rw [hm, mul_zero, show -f 0 - f 0 = (-2 : ℝ) • f 0 by module, norm_smul, norm_smul] at hq
  norm_num at hq
  exact hq

/-- Excess of the velocity correlation over the position correlation. -/
def excess (f : ℝ → E) (s : ℝ) : ℝ := ⟪deriv f 0, deriv f s⟫ - ⟪f 0, f s⟫

theorem excess_zero (f : ℝ → E) : excess f 0 = ‖deriv f 0‖ ^ 2 - ‖f 0‖ ^ 2 := by
  rw [excess, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

private theorem deriv_norm (hs : Stationary f) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ‖deriv f s‖ = ‖deriv f 0‖ := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have h (a : ℝ) := hasDerivAt_iff_tendsto_slope_zero.mp (hd a)
  refine tendsto_nhds_unique (h s).norm ((h 0).norm.congr fun t => ?_)
  rw [norm_smul, norm_smul]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h₁ := hs t 0 s
  have h₂ := hs t t s
  have h₃ := hs 0 0 s
  simp only [zero_add] at h₁ h₂ h₃ ⊢
  rw [norm_sub_sq_real, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    add_comm s t, h₁, h₂, h₃]

/-- The speed inequality for each increment makes the excess at zero
dominate the excess at every parameter. -/
theorem excess_le (hs : Stationary f) (ha : ∀ t, f (t + π) = -f t) (hf : ContDiff ℝ ∞ f)
    (s : ℝ) : excess f s ≤ excess f 0 := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hi : Stationary (fun t => f (t + s) - f t) := hs.increment s
  have ha' (t : ℝ) : f (t + π + s) - f (t + π) = -(f (t + s) - f t) := by
    rw [show t + π + s = t + s + π by ring, ha, ha]
    abel
  have hv : HasDerivAt (fun t => f (t + s) - f t) (deriv f s - deriv f 0) 0 := by
    have h := (hd (0 + s)).comp_add_const 0 s
    rw [zero_add] at h
    exact h.sub (hd 0)
  have hn := pow_le_pow_left₀ (norm_nonneg _) (norm_le_speed hi ha' hv) 2
  have hs₀ := hs 0 0 s
  simp only [zero_add, real_inner_self_eq_norm_sq] at hs₀
  simp only [zero_add] at hn
  rw [norm_sub_sq_real, norm_sub_sq_real, deriv_norm hs hf s, hs₀,
    real_inner_comm (f 0), real_inner_comm (deriv f 0)] at hn
  rw [excess_zero, excess]
  linarith only [hn]

theorem abs_excess_le (hs : Stationary f) (ha : ∀ t, f (t + π) = -f t)
    (hf : ContDiff ℝ ∞ f) (s : ℝ) : |excess f s| ≤ excess f 0 := by
  refine abs_le.mpr ⟨?_, excess_le hs ha hf s⟩
  have h := excess_le hs ha hf (s + π)
  have hd : deriv f (s + π) = -deriv f s := by
    have h₁ := ((hf.differentiable (by simp) (s + π)).hasDerivAt).comp_add_const s π
    have h₂ := ((hf.differentiable (by simp) s).hasDerivAt).neg
    exact h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall ha))
  rw [excess, ha, hd, inner_neg_right, inner_neg_right] at h
  unfold excess at h ⊢
  linarith only [h]

private theorem mixed (hs : Stationary f) (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    ⟪f 0, deriv (deriv f) u⟫ = -⟪deriv f 0, deriv f u⟫ := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t).hasDerivAt
  have hc (a : ℝ) : ⟪f a, deriv f (u + a)⟫ = ⟪f 0, deriv f u⟫ := by
    have h₁ := (hasDerivAt_const u (f a)).inner ℝ ((hd (u + a)).comp_add_const u a)
    have h₂ := (hasDerivAt_const u (f 0)).inner ℝ (hd u)
    rw [inner_zero_left, add_zero] at h₁ h₂
    refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_))
    simpa only [zero_add] using hs 0 t a
  have h := (hd 0).inner ℝ ((hd' (u + 0)).comp_const_add u 0)
  have h₀ := (hasDerivAt_const (0 : ℝ) ⟪f 0, deriv f u⟫).congr_of_eventuallyEq
    (Eventually.of_forall hc)
  have he := h.unique h₀
  rw [add_zero] at he
  linarith only [he]

/-- The second-order equation with a small source, solved from zero. -/
theorem correlation_cosine (hs : Stationary f) (ha : ∀ t, f (t + π) = -f t)
    (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    |⟪f 0, f s⟫ - ‖f 0‖ ^ 2 * cos s| ≤ excess f 0 * |s| := by
  have hd (t : ℝ) : HasDerivAt f (deriv f t) t := (hf.differentiable (by simp) t).hasDerivAt
  have hd' (t : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
    ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) t).hasDerivAt
  have hz : ⟪f 0, deriv f 0⟫ = 0 := by
    have h := (hd 0).norm_sq
    have hc := (hasDerivAt_const (0 : ℝ) (‖f 0‖ ^ 2)).congr_of_eventuallyEq
      (f₁ := fun t => ‖f t‖ ^ 2) (Eventually.of_forall fun t => by
        have h' := hs 0 0 t
        simpa only [zero_add, real_inner_self_eq_norm_sq] using h')
    have he := h.unique hc
    linarith only [he]
  let F (u : ℝ) : ℝ := ⟪f 0, deriv f u⟫ * sin (s - u) + ⟪f 0, f u⟫ * cos (s - u)
  have hF (u : ℝ) : HasDerivAt F (-excess f u * sin (s - u)) u := by
    have hl : HasDerivAt (fun u : ℝ => s - u) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub s
    have h₁ := (hasDerivAt_const u (f 0)).inner ℝ (hd' u)
    have h₂ := (hasDerivAt_const u (f 0)).inner ℝ (hd u)
    rw [inner_zero_left, add_zero] at h₁ h₂
    refine ((h₁.mul hl.sin).add (h₂.mul hl.cos)).congr_deriv ?_
    rw [mixed hs hf, excess]
    ring
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := 0) (y := s)
    (C := excess f 0) (fun u _ => (hF u).hasDerivWithinAt) (fun u _ => by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
        (abs_excess_le hs ha hf u)) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have h₀ : F 0 = ‖f 0‖ ^ 2 * cos s := by
    simp only [F, hz, zero_mul, zero_add, sub_zero, real_inner_self_eq_norm_sq]
  have h₁ : F s = ⟪f 0, f s⟫ := by simp only [F, sub_self, sin_zero, cos_zero]; ring
  rw [h₀, h₁, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hb
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
