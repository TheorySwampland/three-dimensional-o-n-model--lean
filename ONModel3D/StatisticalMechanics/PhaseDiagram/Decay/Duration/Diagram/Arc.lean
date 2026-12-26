module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Layer

/-! Choosing a short arc of angles with common upper modulus and a geometric mean lower
bound on prescribed increments. This is the form of (5)-(6) needed for a single order of
the visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)

variable {n : ℕ} {L : ℝ} {p : Fin n → Space} {σ : Equiv.Perm (Fin n)}

theorem angle_field (hL : 1 ≤ L) (hp : ∀ v, p v ≠ p (σ v))
    (hd : ∀ k l, ‖p k - p l‖ ≤ L) :
    ∃ θ : Fin n → ℝ, (∀ k l, |θ k - θ l| ≤ 12 * (4 * L + 2) * √‖p k - p l‖) ∧
      ∏ v, rate * (√‖p v - p (σ v)‖ / (8 * L)) ≤ ∏ v, |θ v - θ (σ v)| := by
  choose t ht using fun v => hat_far hL (hp v) (hd v (σ v))
  let T := univ.image t
  let b (v : Fin n) (a : T) := hat (p v) a.val - hat (p (σ v)) a.val
  let w (v : Fin n) := √‖p v - p (σ v)‖ / (8 * L)
  have hL0 := one_pos.trans_le hL
  have hw (v) : 0 < w v := div_pos (Real.sqrt_pos.mpr
    (norm_pos_iff.mpr (sub_ne_zero.mpr (hp v)))) (by positivity)
  obtain ⟨ξ, hξ, hb⟩ := linear_sample b w hw fun v =>
    ⟨⟨t v, mem_image_of_mem t (mem_univ v)⟩, ht v⟩
  refine ⟨fun v => field ξ (p v), fun k l => field_bound hξ hL (hd k l), ?_⟩
  simp only [field_sub]
  exact hb

/-- Angles measured from one center, with no dependence on the number of marks in
the exponential base `c`. -/
theorem angle_sample (hL : 1 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (p : Fin n → Space) (σ : Equiv.Perm (Fin n)),
      (∀ v, p v ≠ p (σ v)) → (∀ k l, ‖p k - p l‖ ≤ L) →
      ∃ θ : Fin n → ℝ, (∀ k l, |θ k - θ l| ≤ min 1 (√‖p k - p l‖)) ∧
        ∏ v, c * √‖p v - p (σ v)‖ ≤ ∏ v, |θ v - θ (σ v)| := by
  let B := 12 * (4 * L + 2)
  let A := B * L
  have hL0 := one_pos.trans_le hL
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨rate / (8 * L) / A, div_pos (div_pos rate_pos (by positivity)) hA,
    fun {n} p σ hp hd => ?_⟩
  obtain ⟨θ, hθ, hprod⟩ := angle_field hL hp hd
  refine ⟨fun k => θ k / A, fun k l => ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hA, div_le_iff₀ hA]
    refine (hθ k l).trans ?_
    have hs : √‖p k - p l‖ ≤ L := Real.sqrt_le_iff.mpr ⟨hL0.le, by nlinarith [hd k l]⟩
    rw [min_mul_of_nonneg _ _ hA.le, one_mul, le_min_iff]
    refine ⟨mul_le_mul_of_nonneg_left hs hB.le, ?_⟩
    rw [mul_comm (√_)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB.le hL)
      (Real.sqrt_nonneg _)
  · have he (v : Fin n) :
        rate / (8 * L) / A * √‖p v - p (σ v)‖ = rate * (√‖p v - p (σ v)‖ / (8 * L)) / A := by
      ring
    simp only [he, ← sub_div, abs_div, abs_of_pos hA, prod_div_distrib]
    exact div_le_div_of_nonneg_right (by simpa only [prod_div_distrib] using hprod)
      (prod_nonneg fun _ _ => hA.le)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
