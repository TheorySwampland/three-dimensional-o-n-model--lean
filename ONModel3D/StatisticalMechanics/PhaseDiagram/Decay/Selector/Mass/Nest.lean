module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass.Tower
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! The estimates of `Nested` for the Newton kernels in thin tubes,
non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} [LinearOrder ι] {c : ι → Fin 3 → ℝ} {δ l : ι → ℝ} {x : Space} {θ a : ℝ} {n : ℕ}

theorem norm_le_sum (v : Space) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

theorem Tower.log_margin (h : Tower c δ l x θ) (n : ℕ) : 0 ≤ Real.log (2 * (n + 1) / θ) := by
  refine Real.log_nonneg ?_
  rw [one_le_div h.margin.1]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [h.margin.2]

/-- A quotient by the normalization is at most the error. -/
theorem Tower.share (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) (i : ι)
    {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 2 * (105 + (n + 1) + Real.log (2 * (n + 1) / θ))) :
    ENNReal.ofReal (norm δ l i) * ENNReal.ofReal (δ i ^ 2 * b) ≤ ENNReal.ofReal (fault θ n a) := by
  have hδ := h.width i
  have hl := h.log_pos i
  rw [← ENNReal.ofReal_mul (by rw [norm]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : norm δ l i * (δ i ^ 2 * b) = b / (2 * Real.log (l i / δ i)) := by
    rw [norm]; field_simp
  rw [h1, fault, div_le_div_iff₀ (by positivity) ha]
  calc b * a ≤ b * Real.log (l i / δ i) := mul_le_mul_of_nonneg_left (hL i) hb0
    _ ≤ 2 * (105 + (n + 1) + Real.log (2 * (n + 1) / θ)) * Real.log (l i / δ i) := by gcongr
    _ = _ := by ring

theorem Tower.upper (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) (i : ι)
    (y : Space) : ∫⁻ u, kernel c δ l i y u ≤ 1 + ENNReal.ofReal (fault θ n a) := by
  have hδ := h.width i
  have hl := h.log_pos i
  have hs := h.shape i
  have h0 := h.log_margin n
  have h1 := lintegral_kernel (c := c) (δ := δ) (l := l) i y univ
  rw [Measure.restrict_univ, inter_univ] at h1
  rw [h1]
  refine (mul_le_mul_right (mass_le hδ (by linarith) (c i) y) _).trans ?_
  have h2 : Real.log (1 + l i / δ i) ≤ Real.log (l i / δ i) + 1 := by
    have hr : 1 ≤ l i / δ i := (one_le_div hδ).mpr (by linarith)
    calc Real.log (1 + l i / δ i) ≤ Real.log (2 * (l i / δ i)) :=
          Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (l i / δ i) := Real.log_mul two_ne_zero (by linarith)
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  have h3 : δ i ^ 2 * (2 * Real.log (1 + l i / δ i) + 50) ≤
      δ i ^ 2 * (2 * Real.log (l i / δ i)) + δ i ^ 2 * 52 := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  refine add_le_add (le_of_eq ?_) (h.share ha hL i (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))
  rw [← ENNReal.ofReal_mul (by rw [norm]; positivity), ← ENNReal.ofReal_one]
  congr 1
  rw [norm]
  field_simp

theorem Tower.near (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) (i : ι)
    (y : Space) : ∫⁻ u in Metric.closedBall x (δ i), kernel c δ l i y u ≤
      ENNReal.ofReal (fault θ n a) := by
  have hδ := h.width i
  have h0 := h.log_margin n
  rw [lintegral_kernel i y]
  have hsub : tube c δ l i ∩ Metric.closedBall x (δ i) ⊆
      slab (fun k => x k - δ i) (sides (2 * δ i) (2 * δ i)) := fun u hu k => by
    have h1 := (coord_le (u - x) k).trans (by simpa [dist_eq_norm] using hu.2)
    rw [PiLp.sub_apply, abs_le] at h1
    have h2 : sides (2 * δ i) (2 * δ i) k = 2 * δ i := by fin_cases k <;> rfl
    rw [h2]
    exact ⟨by linarith, by linarith⟩
  refine (mul_le_mul_right ((lintegral_mono_set hsub).trans
    (mass_le (by positivity) (by positivity) _ y)) _).trans ?_
  have h3 : (2 * δ i) ^ 2 * (2 * Real.log (1 + 2 * δ i / (2 * δ i)) + 50) ≤ δ i ^ 2 * 208 := by
    rw [div_self (by positivity)]
    have : Real.log (1 + 1) ≤ 1 := by norm_num; linarith [Real.log_two_lt_d9]
    nlinarith [sq_nonneg (δ i)]
  exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal h3) _).trans (h.share ha hL i (by norm_num)
    (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))

theorem sides_nonneg {δ l : ℝ} (hδ : 0 ≤ δ) (hl : 0 ≤ l) (k : Fin 3) : 0 ≤ sides δ l k := by
  fin_cases k <;> assumption

theorem Tower.far (h : Tower c δ l x θ) (ha : 0 < a) (hL : ∀ i, a ≤ Real.log (l i / δ i)) {i j : ι}
    (hij : i < j) {y : Space} (hy : y ∉ Metric.closedBall x (δ i)) :
    ∫⁻ u, kernel c δ l j y u ≤ ENNReal.ofReal (fault θ n a) := by
  have hδ := h.width j
  have hδi := h.width i
  have hs := h.shape j
  have h0 := h.log_margin n
  have h1 := lintegral_kernel (c := c) (δ := δ) (l := l) j y univ
  rw [Measure.restrict_univ, inter_univ] at h1
  rw [h1]
  have hy' : δ i < ‖y - x‖ := by simpa [dist_eq_norm] using hy
  have hfar : ∀ u ∈ tube c δ l j, δ i / 2 ≤ ‖y - u‖ := fun u hu => by
    have h2 : ‖x - u‖ ≤ 2 * l j := by
      refine (norm_le_sum _).trans ?_
      have h3 (k : Fin 3) : |(x - u) k| ≤ sides (δ j) (l j) k := by
        have h4 := h.center j k
        have h5 := hu k
        rw [PiLp.sub_apply, abs_le]
        exact ⟨by linarith [h4.1, h5.2], by linarith [h4.2, h5.1]⟩
      have h6 : |(x - u) 0| ≤ δ j := h3 0
      have h7 : |(x - u) 1| ≤ δ j := h3 1
      have h8 : |(x - u) 2| ≤ l j := h3 2
      linarith
    have h3 := norm_sub_le_norm_sub_add_norm_sub y u x
    rw [norm_sub_rev u x] at h3
    linarith [(h.short i j hij).1]
  refine (mul_le_mul_right (lintegral_far (measurableSet_slab _ _) (half_pos hδi) y hfar) _).trans ?_
  rw [volume_slab _ _ (sides_nonneg hδ.le (by linarith)), ← ENNReal.ofReal_mul (by positivity)]
  have h4 : (δ i / 2)⁻¹ * (sides (δ j) (l j) 0 * sides (δ j) (l j) 1 * sides (δ j) (l j) 2) ≤
      δ j ^ 2 * 1 := by
    change (δ i / 2)⁻¹ * (δ j * δ j * l j) ≤ _
    rw [inv_div, div_mul_eq_mul_div, div_le_iff₀ hδi]
    have := (h.short i j hij).1
    nlinarith [sq_nonneg (δ j), mul_nonneg (sq_nonneg (δ j)) (by linarith : 0 ≤ l j)]
  exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal h4) _).trans (h.share ha hL j zero_le_one
    (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Mass
end
