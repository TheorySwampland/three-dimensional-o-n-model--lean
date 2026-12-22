module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Phi
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Scale

/-! Relative variation of the differential on one dyadic scale.
Using differences of derivatives in the chain rule gives the same
contraction as the second derivative estimate in growth/height. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

variable {n : ℕ} {a b θ : ℝ} {F : Space → ℝ}

structure Variation (F : Space → ℝ) (n : ℕ) (a : ℝ) : Prop where
  diff : Differentiable ℝ F
  pos : ∀ x, 0 < ‖fderiv ℝ F x‖
  bound : ∀ x y, ‖x-y‖ ≤ 64 * (2:ℝ)^n →
    ‖fderiv ℝ F x - fderiv ℝ F y‖ * (2:ℝ)^n ≤ a * ‖x-y‖ * ‖fderiv ℝ F y‖

theorem Variation.mono (h : Variation F n a) (hab : a ≤ b) : Variation F n b :=
  ⟨h.diff,h.pos,fun x y hxy => (h.bound x y hxy).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) (norm_nonneg _))⟩

theorem Variation.initial (n : ℕ) (ha : 0 ≤ a) :
    Variation (fun x => x 0) n a := by
  let e : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) 0
  have he : e ≠ 0 := by
    intro h
    have ht := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
    simp [e] at ht
  change Variation (⇑e) n a
  refine ⟨e.differentiable,fun x => ?_,fun x y _ => ?_⟩
  · rw [e.fderiv]
    exact norm_pos_iff.mpr he
  · rw [e.fderiv,e.fderiv,sub_self,norm_zero,zero_mul]
    positivity

theorem Variation.half (h : Variation F (n+1) a) :
    Variation F n (a/2) := by
  refine ⟨h.diff,h.pos,fun x y hxy => ?_⟩
  have ht := h.bound x y (by rw [pow_succ]; linarith only [hxy,norm_nonneg (x-y)])
  rw [pow_succ] at ht
  linarith only [ht]

private theorem diff_comp (A B : Space →L[ℝ] ℝ) (P Q : Space →L[ℝ] Space) :
    ‖A.comp P - B.comp Q‖ ≤ ‖A-B‖ * ‖P‖ + ‖B‖ * ‖P-Q‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (B.comp P) _).trans ?_
  rw [← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
  exact add_le_add ((A-B).opNorm_comp_le _) (B.opNorm_comp_le _)

private theorem composed_bound {A B : Space →L[ℝ] ℝ} {P Q : Space →L[ℝ] Space}
    {d r : ℝ} (ha : 0 ≤ a) (hθ : 0 ≤ θ) (hd : 0 < d) (hr : 0 ≤ r)
    (h : ‖A-B‖ * (d*2) ≤ a * (11/10*r) * ‖B‖) (hp : ‖P‖ ≤ 11/10)
    (hq : 9/10 * ‖B‖ ≤ ‖B.comp Q‖)
    (he : ‖P-Q‖ ≤ 12*θ/(d*2)*r) :
    ‖A.comp P - B.comp Q‖ * d ≤ (3/4*a + 12*θ)*r*‖B.comp Q‖ := by
  have h₀ := mul_le_mul_of_nonneg_left hp (norm_nonneg (A-B))
  have ht := mul_le_mul_of_nonneg_right
    ((diff_comp A B P Q).trans (add_le_add h₀ (mul_le_mul_of_nonneg_left he (norm_nonneg _)))) hd.le
  rw [add_mul,mul_assoc ‖B‖,show 12*θ/(d*2)*r*d = 6*θ*r by field_simp; ring] at ht
  refine ht.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hq (by positivity)))
  linarith only [h,mul_nonneg (mul_nonneg ha hr) (norm_nonneg B),
    mul_nonneg (mul_nonneg hθ hr) (norm_nonneg B)]

theorem Variation.step (h : Variation F (n+1) a) (ha : 0 ≤ a) (c : Coeff)
    (hθ : 0 ≤ θ) (ht : 12*θ ≤ 1/10) :
    Variation (F ∘ phi c θ (2^(n+1))) n (3/4*a + 12*θ) := by
  let d := (2:ℝ)^(n+1)
  have hd : 0 < d := by unfold d; positivity
  let p := phi c θ d
  have hp : Differentiable ℝ p := differentiable_phi c θ hd
  have he (x) : fderiv ℝ (F ∘ p) x = (fderiv ℝ F (p x)).comp (fderiv ℝ p x) :=
    fderiv_comp x (h.diff _) (hp _)
  have hlo (y) : 9/10 * ‖fderiv ℝ F (p y)‖ ≤ ‖(fderiv ℝ F (p y)).comp (fderiv ℝ p y)‖ :=
    (mul_le_mul_of_nonneg_right (by linarith only [ht] : (9:ℝ)/10 ≤ 1-12*θ)
      (norm_nonneg _)).trans (norm_comp_phi_lower _ c hθ hd y)
  change Variation (F ∘ p) n _
  refine ⟨h.diff.comp hp,fun x => ?_,fun x y hxy => ?_⟩
  · rw [he]
    exact lt_of_lt_of_le (mul_pos (by norm_num) (h.pos _)) (hlo x)
  · have hl : ‖p x-p y‖ ≤ 11/10 * ‖x-y‖ := (norm_phi_lipschitz c hθ hd x y).trans
      (mul_le_mul_of_nonneg_right (by linarith only [ht]) (norm_nonneg _))
    rw [he,he]
    apply composed_bound ha hθ (by positivity) (norm_nonneg _) _
      ((norm_fderiv_phi_le c hθ hd x).trans (by linarith only [ht])) (hlo y)
      (by rw [← pow_succ]; exact norm_fderiv_phi_sub_le c hθ hd x y)
    rw [← pow_succ]
    refine (h.bound _ _ ?_).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl ha) (norm_nonneg _))
    rw [pow_succ]
    linarith only [hl,hxy,norm_nonneg (x-y)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
