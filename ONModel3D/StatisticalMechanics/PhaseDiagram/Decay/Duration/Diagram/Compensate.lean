module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Arc
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Direct

/-! Turning the sampled angles into directions. The common lower constant applies to
the product of the normalized edges of one prescribed permutation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {N : ℕ+} {i j m : Fin N} {n : ℕ} {L c : ℝ}

theorem compensate_prod {d x : Fin n → ℝ} (hd : ∀ v, 0 < d v) (hx : ∀ v, |x v| ≤ 1)
    (hc : 0 < c) (h : ∏ v, c * √(d v) ≤ ∏ v, |x v|) :
    (2 / Real.pi ^ 2 * c ^ 2) ^ n ≤ ∏ v, (1 - Real.cos (x v)) * (d v)⁻¹ := by
  let A := 2 / Real.pi ^ 2
  have h0 : 0 < A := by unfold A; positivity
  have h1 (v) : A * |x v| ^ 2 ≤ 1 - Real.cos (x v) := by
    rw [sq_abs]
    have h2 := Real.cos_le_one_sub_mul_cos_sq (x := x v)
      ((hx v).trans (by linarith [Real.pi_gt_three]))
    unfold A
    linarith
  have h2 : 0 ≤ ∏ v, c * √(d v) := prod_nonneg fun _ _ => by positivity
  calc _ = ∏ v, A * (c * √(d v)) ^ 2 * (d v)⁻¹ := by
            have he (v) : A * (c * √(d v)) ^ 2 * (d v)⁻¹ = A * c ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (hd v).le, ← mul_assoc, mul_inv_cancel_right₀ (hd v).ne']
            simp only [he, prod_const, card_univ, Fintype.card_fin, A]
    _ ≤ ∏ v, A * |x v| ^ 2 * (d v)⁻¹ := by
      simp only [prod_mul_distrib, prod_pow]
      rw [prod_mul_distrib] at h2 h
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h 2) (prod_nonneg fun _ _ => h0.le))
        (prod_nonneg fun v _ => inv_nonneg.mpr (hd v).le)
    _ ≤ _ := prod_le_prod₀ (fun v _ => mul_nonneg (by positivity) (inv_nonneg.mpr (hd v).le))
      fun v _ => mul_le_mul_of_nonneg_right (h1 v) (inv_nonneg.mpr (hd v).le)

theorem compensate_le {x d : ℝ} (hd : 0 ≤ d) (hx : |x| ≤ √d) :
    (1 - Real.cos x) * d⁻¹ ≤ 1 := by
  rcases hd.eq_or_lt with rfl | hd'
  · simp
  rw [← div_eq_mul_inv, div_le_iff₀ hd', one_mul]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs, Real.sq_sqrt hd] at hs
  linarith [Real.one_sub_sq_div_two_le_cos (x := x)]

/-- Uniform compensation for a specified order of visits, nullcone/diagram.md (5)-(6). -/
theorem compensate (hj : j ≠ i) (hm : m ≠ i) (hjm : j ≠ m) (hL : 1 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → ∀ (p : Fin n → Space) (σ : Equiv.Perm (Fin n)),
      (∀ v, p v ≠ p (σ v)) → (∀ k l, ‖p k - p l‖ ≤ L) →
      ∃ (f : Fin n → Fin N → ℝ) (g : Fin N → ℝ),
        (∀ k, ∑ a ∈ univ.erase i, f k a ^ 2 = 1) ∧ ∑ a ∈ univ.erase i, g a ^ 2 = 1 ∧
          (∀ k, 1 ≤ skew i g (f k)) ∧ (∀ k l, edge i f p k l ≤ 1) ∧
          c ^ n ≤ ∏ v, edge i f p v (σ v) := by
  obtain ⟨c, hc, ha⟩ := angle_sample hL
  refine ⟨2 / Real.pi ^ 2 * c ^ 2, by positivity, fun n hn p σ hp hd => ?_⟩
  obtain ⟨θ, hθ, h⟩ := ha p σ hp hd
  let o : Fin n := ⟨0, hn⟩
  refine ⟨fun k => turned j m (θ k), turned j m (θ o + Real.pi),
    fun _ => turned_unit hj hm hjm _, turned_unit hj hm hjm _, fun k => ?_, fun k l => ?_, ?_⟩
  · rw [skew, turned_dot hj hm hjm, show θ o + Real.pi - θ k = θ o - θ k + Real.pi by ring,
      Real.cos_add_pi]
    have h1 := (sq_le_one_iff_abs_le_one _).mpr ((le_min_iff.mp (hθ o k)).1)
    linarith [Real.one_sub_sq_div_two_le_cos (x := θ o - θ k)]
  · rw [edge, skew, turned_dot hj hm hjm]
    exact compensate_le (norm_nonneg _) (le_min_iff.mp (hθ k l)).2
  · simp only [edge, skew, turned_dot hj hm hjm]
    exact compensate_prod (d := fun v => ‖p v - p (σ v)‖) (x := fun v => θ v - θ (σ v))
      (fun v => norm_pos_iff.mpr (sub_ne_zero.mpr (hp v)))
      (fun v => (le_min_iff.mp (hθ v (σ v))).1) hc h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
