module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Differential

/-! Local slope of an entire sub-block relative to the old slope.
The argument drifts by at most one parent length. This keeps
all derivative comparisons in the original parent neighborhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

variable {F : Space → ℝ} {θ a : ℝ} {v n : ℕ} (ω : ℕ → Coeff)

theorem block_norm (hθ : 0 ≤ θ) (hs : 12*θ*n ≤ 1/2) (v : ℕ) (x : Space) :
    ‖fderiv ℝ (block ω θ v n) x‖ ≤ 2 := by
  refine (norm_fderiv_le_of_lip' ℝ (Real.exp_pos _).le
    (Filter.Eventually.of_forall fun y => norm_block_lipschitz ω hθ v n y x)).trans ?_
  refine (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith only [hs])).trans ?_
  rw [div_le_iff₀ (by linarith only [hs])]
  linarith only [hs]

theorem block_error (hθ : 0 ≤ θ) (hs : 12*θ*n ≤ 1/2) (v : ℕ) (x : Space) :
    ‖fderiv ℝ (block ω θ v n) x - ContinuousLinearMap.id ℝ Space‖ ≤ 24*θ*n := by
  induction n generalizing v with
  | zero =>
    change ‖fderiv ℝ id x - ContinuousLinearMap.id ℝ Space‖ ≤ _
    simp
  | succ n ih =>
    have h := ih (by rw [Nat.cast_succ] at hs; linarith only [hs,hθ]) (v-1)
    let P := fderiv ℝ (block ω θ (v-1) n) x
    let A := fderiv ℝ (phi (ω v) θ (2^v)) (block ω θ (v-1) n x)
    have hP : ‖P‖ ≤ 2 :=
      block_norm ω hθ (by rw [Nat.cast_succ] at hs; linarith only [hs,hθ]) _ _
    have ht : ‖A.comp P - P‖ ≤ 12*θ*2 := by
      have he := (A - ContinuousLinearMap.id ℝ Space).opNorm_comp_le P
      rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp] at he
      exact he.trans (mul_le_mul (norm_fderiv_phi_error _ hθ (by positivity) _) hP
        (norm_nonneg _) (by positivity))
    rw [fderiv_block_succ,Nat.cast_succ]
    exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans ((add_le_add ht h).trans_eq (by ring))

theorem Variation.local_gradient (h : Variation F v a) (ha : 0 ≤ a)
    (hθ : 0 ≤ θ) (hs : 12*θ*n ≤ 1/2) {x z : Space} (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^v) :
    ‖fderiv ℝ (F ∘ block ω θ v n) x - fderiv ℝ F z‖ ≤
      (64*a + 24*θ*n) * ‖fderiv ℝ F z‖ := by
  let B := block ω θ v n
  let P := fderiv ℝ B x
  let A := fderiv ℝ F z
  let C := fderiv ℝ F (B x)
  have hd : ‖B x-z‖ ≤ 32 * (2:ℝ)^v := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    have hb := (norm_block_sub_le ω hθ v n x).trans
      (mul_le_mul_of_nonneg_right hs (by positivity))
    unfold B
    linarith only [hb,hx,norm_nonneg (x-z)]
  have hc : ‖C-A‖ ≤ 32*a*‖A‖ := by
    apply le_of_mul_le_mul_right _ (show 0 < (2:ℝ)^v by positivity)
    exact (h.bound _ _ (by linarith only [hd,norm_nonneg (B x-z)])).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd ha)
        (norm_nonneg _)).trans_eq (by unfold A; ring))
  have hP : ‖P‖ ≤ 2 := block_norm ω hθ hs _ _
  have he : ‖C.comp P - A.comp P‖ ≤ 32*a*‖A‖ * 2 := by
    rw [← ContinuousLinearMap.sub_comp]
    exact ((C-A).opNorm_comp_le P).trans (mul_le_mul hc hP (norm_nonneg _) (by positivity))
  have hf := A.opNorm_comp_le (P-ContinuousLinearMap.id ℝ Space)
  rw [ContinuousLinearMap.comp_sub,ContinuousLinearMap.comp_id] at hf
  have hg := hf.trans (mul_le_mul_of_nonneg_left (block_error ω hθ hs v x) (norm_nonneg _))
  rw [fderiv_comp x (h.diff _) (differentiable_block ω θ v n x)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.comp P) _).trans ((add_le_add he hg).trans_eq ?_)
  unfold A
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
