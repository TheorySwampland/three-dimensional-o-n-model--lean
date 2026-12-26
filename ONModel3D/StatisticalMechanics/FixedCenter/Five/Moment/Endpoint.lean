module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Quadratic

/-! The small-radius displacement term of `centerstep/velocity.md`, with
the exponent from `centerstep/rate.md`. The quadratic cap gain is retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Split Real

private theorem absorb (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ℕ) {A r T : ℝ}, 0 ≤ A → 0 ≤ r → 0 ≤ T →
      4*capFactor K*A + r + (1+capFactor K)*(T+decay D K) ≤
        C*(1+(K:ℝ))^4*(A+r+T+exp (-(K:ℝ))) := by
  let L := exp (D^2/2 * exp 1)
  have hl : 0 < L := exp_pos _
  refine ⟨8192 + 2049*L, by positivity, fun K A r T hA hr hT => ?_⟩
  let B := (8192 + 2049*L)*(1+(K:ℝ))^4
  have hp : (1:ℝ) ≤ (1+(K:ℝ))^4 := one_le_pow₀ (by simp)
  have hb : 4*capFactor K ≤ B := by
    unfold capFactor B
    linarith only [mul_pos hl (zero_lt_one.trans_le hp)]
  have hc : 1 + capFactor K ≤ B := by linarith only [hb, capFactor_ge K]
  have hd : (1+capFactor K)*L ≤ B := by
    unfold capFactor B
    linarith only [hp, mul_le_mul_of_nonneg_right hp hl.le]
  rw [mul_add (1+capFactor K), decay, ← mul_assoc (1+capFactor K), ← add_assoc,
    mul_add B, mul_add B, mul_add B]
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hb hA)
    (le_mul_of_one_le_left hr (by linarith only [hc,capFactor_ge K])))
    (mul_le_mul_of_nonneg_right hc hT)) (mul_le_mul_of_nonneg_right hd (exp_pos _).le)

private theorem scaled_cap {l y b : ℝ} (hl : 1 ≤ l) (hy : 0 < y) (hy' : y ≤ 1) :
    (2*b/y)^2 ≤ 4*b^2*y^(-l-1) := by
  have he : (2*b/y)^2 = 4*b^2*y^(-(2:ℝ)) := by
    rw [Real.rpow_neg hy.le, Real.rpow_two, div_pow, div_eq_mul_inv]
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hy hy' (by linarith only [hl])) (by positivity)

/-- Symmetric endpoint cost at one site under the positive tilt. -/
theorem endpoint (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ (s : E → ℝ) {d : V → ℝ}, Box d →
      ∀ (i : V) (K : ℕ) {l r b : ℝ}, 1 ≤ l → 0 < r → 0 ≤ b →
      avg d (plus u v J s d) (fun w => min (w i) (2*b) - min ((d-w) i) (2*b)) ≤
        C*(1+(K:ℝ))^4*(b^2*(if r ≤ d i then d i^(-l-1)*shift u v J s d i else 0) +
          r + tailAvg u v J s d i K + exp (-(K:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := absorb D
  refine ⟨C,hC,?_⟩
  intro V E _ _ _ u v J h s d hd i K l r b hl hr hb
  have hs := shift_nonneg u v h.strength s hd i
  have ht := tailAvg_nonneg h s hd i K
  have hk := zero_le_one.trans (capFactor_ge K)
  have hy := hd.pos i
  have he : 0 ≤ (1+capFactor K)*(tailAvg u v J s d i K + decay D K) := by
    unfold decay
    positivity
  split
  · refine le_trans ?_ (hc K (by positivity) hr.le ht)
    have hu := clip_le h s hd i K (a := 2*b/d i) (by positivity)
    rw [mul_div_cancel₀ _ hy.ne'] at hu
    refine hu.trans (add_le_add_left ?_ _)
    have hv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (scaled_cap (b := b) hl hy (hd.small i)) hk) hs
    linarith only [hv,hr]
  · rename_i hi
    refine le_trans ?_ (hc K (mul_nonneg (sq_nonneg b) le_rfl) hr.le ht)
    rw [mul_zero, mul_zero, zero_add]
    exact (clip_mem u v h.strength s hd i (2*b)).2.trans
      ((shift_le u v h.strength s hd i).trans ((le_of_not_ge hi).trans (le_add_of_nonneg_right he)))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
