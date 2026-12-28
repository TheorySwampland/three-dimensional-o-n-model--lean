module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transport of the drift and both speed bounds through the inverse
coordinate chart. Strict differentiability at the origin suffices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {J : E ≃L[ℝ] F} {A : ℝ}

private theorem transform_error (hA : 0 < A) (hu : ∀ v, ‖J v‖ ≤ A * ‖v‖)
    (hl : ∀ v, ‖v‖ ≤ A * ‖J v‖) {η t r : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hη : t * (A + 2) * A ≤ η) {v u : E} {y : F}
    (hv : ‖y - J v‖ ≤ t * ‖v‖) (he : ‖v - u‖ ≤ t * ‖u‖ + r) :
    ‖y - J u‖ ≤ η * ‖J u‖ + (A + 1) * r := by
  have htv := mul_le_mul_of_nonneg_left (norm_sub_norm_le v u) ht.le
  have he' := mul_le_of_le_one_left (norm_nonneg (v - u)) ht'
  have ht' : t * (A + 2) * ‖u‖ ≤ η * ‖J u‖ := by
    apply (mul_le_mul_of_nonneg_left (hl u) (by positivity : 0 ≤ t * (A + 2))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hη (norm_nonneg _)
  have hJ := hu (v - u)
  rw [map_sub] at hJ
  linarith only [norm_sub_le_norm_sub_add_norm_sub y (J v) (J u), htv, he', ht', hv,
    hJ, mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ A + 1)]

/-- Along each visit, the force in the new coordinates is the derivative
at zero applied to the old force. The derivative error is estimated
relative to the true displacement before changing coordinates. -/
theorem chart {l : Filter ℕ} {x : ℕ → E} {w ε : ℕ → ℝ} {f : E → E} {c b : ℝ}
    (h : Drift l x w ε f c b) (hc : 0 < c) (hb : 0 ≤ b) {g : E → F} {f' : F → F}
    (hg : HasStrictFDerivAt g (J : E →L[ℝ] F) 0) (hz : g 0 = 0)
    (hf : ∀ᶠ i in l, J (f (x i)) = f' (g (x i))) :
    ∃ c' > (0 : ℝ), ∃ b' ≥ (0 : ℝ), Drift l (g ∘ x) w ε f' c' b' := by
  let K := ‖(J : E →L[ℝ] F)‖ + ‖(J.symm : F →L[ℝ] E)‖ + 1
  have hK : 0 < K := by unfold K; positivity
  have hu : ∀ v, ‖J v‖ ≤ K * ‖v‖ :=
    (J : E →L[ℝ] F).le_of_opNorm_le (by
      unfold K
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans (lt_add_one _).le)
  have hl (v : E) : ‖v‖ ≤ K * ‖J v‖ := by
    have hb : ‖(J.symm : F →L[ℝ] E)‖ ≤ K :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (lt_add_one _).le
    calc
      ‖v‖ = ‖J.symm (J v)‖ := by rw [J.symm_apply_apply]
      _ ≤ K * ‖J v‖ := (J.symm : F →L[ℝ] E).le_of_opNorm_le hb _
  have hd {t : ℝ} (ht : 0 < t) : ∀ᶠ i in l,
      ‖g (x (i+1)) - g (x i) - J (x (i+1) - x i)‖ ≤ t * ‖x (i+1) - x i‖ :=
    (h.tendsto_next.prodMk_nhds h.near).eventually (hg.isLittleO.bound ht)
  refine ⟨c / (2 * K), by positivity, (K + 1) * b, by positivity,
    ?_, h.cost, h.nonneg, ?_, ?_, ?_⟩
  · simpa only [hz] using hg.continuousAt.tendsto.comp h.near
  · filter_upwards [h.upper, hd zero_lt_one] with i hi he
    simp only [Function.comp_apply]
    have hn := norm_sub_norm_le (g (x (i+1)) - g (x i)) (J (x (i+1) - x i))
    linarith only [hn, he, hu (x (i+1) - x i),
      mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ K + 1)]
  · filter_upwards [h.lower, hd (div_pos (half_pos zero_lt_one) hK)] with i hi he
    intro hlarge
    rw [norm_sub_rev] at he
    have hn := norm_sub_norm_le (J (x (i+1) - x i)) (g (x (i+1)) - g (x i))
    have hm := mul_le_mul_of_nonneg_left (hn.trans he) hK.le
    rw [← mul_assoc, mul_div_cancel₀ _ hK.ne'] at hm
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [Function.comp_apply]
    linarith only [hi hlarge, hl (x (i+1) - x i), hm]
  intro η hη
  let t := min 1 (η / K / (K + 2))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht' : t * (K + 2) * K ≤ η :=
    (le_div_iff₀ hK).mp ((le_div_iff₀ (by positivity)).mp (min_le_right _ _))
  obtain ⟨B, hB⟩ := h.error t ht
  refine ⟨(K + 1) * B, ?_⟩
  filter_upwards [hB, hd ht, hf] with i he hi hj
  simp only [Function.comp_apply, ← hj, mul_assoc (K + 1)]
  exact transform_error hK hu hl ht (min_le_left _ _) ht' hi he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Drift
