module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Row

/-! For Newton covariance the same compact majorant controls both spin
components. Dilating it yields five powers of the radius in the variance
and the corresponding gain at every even order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory OrderedPhase OrderedPhase.Flat QFTInfra.Foundation

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.local_moment (h : InWindow D P) (hn : Newton P) :
    Wick.HasLocalMoment P := by
  obtain ⟨c, _, hc⟩ := hn
  obtain ⟨χ, hχ, hχ₀, hχ₁⟩ := exists_dominating_window 1
  intro m
  let A := 2 * (4 * Real.exp 1 * m) ^ m * |c * newtonPair χ χ| ^ m
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨(2 : ℝ) ^ (2*m) * (2 * A) + 1, by positivity, ?_⟩
  intro x r M hr hM f hf hs
  let g := scaledWindow χ x hr
  have hg : HasCompactSupport (⇑g) := scaledWindow_compact hχ x hr
  have hdom (i : Fin (2 : ℕ+)) (y : Point 2) : |projectTest i f y| ≤ (M • g) y := by
    rw [smul_apply, smul_eq_mul]
    rcases le_or_gt ‖y - x‖ r with hy | hy
    · have hy' : g y = 1 := by
        rw [scaledWindow_apply]
        apply hχ₁
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      rw [hy', mul_one, projectTest_apply]
      exact (PiLp.norm_apply_le (f y) i).trans (hf y)
    · rw [projectTest_apply, hs y hy, PiLp.zero_apply, abs_zero, scaledWindow_apply]
      exact mul_nonneg hM (hχ₀ _)
  have hv (i : Fin (2 : ℕ+)) :
      (∫ ω, ω (componentTest i (M • g)) ^ 2 ∂P.toMeasure) ≤
        |c * newtonPair χ χ| * (r ^ 5 * M ^ 2) := by
    have he := h.pair_direction (EuclideanSpace.single i 1) g g
    rw [hc g g hg hg, newtonPair_scaledWindow, PiLp.norm_single, norm_one,
      one_pow, one_mul] at he
    simp only [component_smul, map_smul, smul_eq_mul, mul_pow, integral_const_mul]
    simp only [sq]
    change M * M * (∫ ω, ω (directionTest (EuclideanSpace.single i 1) g) *
      ω (directionTest (EuclideanSpace.single i 1) g) ∂P.toMeasure) ≤ _
    rw [he]
    calc
      _ = c * newtonPair χ χ * (r ^ 5 * (M * M)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hi (i : Fin (2 : ℕ+)) :
      (∫ ω, ω (componentTest i (projectTest i f)) ^ (2*m) ∂P.toMeasure) ≤
        A * (r ^ 5 * M ^ 2) ^ m := by
    refine (h.even_le i _ _ (hg.smul_left (f := fun _ => M)) (hdom i) m).trans ?_
    have he := pow_le_pow_left₀ (integral_nonneg fun _ => sq_nonneg _) (hv i) m
    rw [mul_pow] at he
    exact (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ 2 * (4 * Real.exp 1 * m) ^ m)).trans_eq (mul_assoc _ _ _).symm
  have hint (v : SpinTest 2) : Integrable (fun ω : Field 2 => ω v ^ (2*m)) P.toMeasure := by
    obtain ⟨_, _, _, _, hl⟩ := h
    simpa only [Fin.prod_const] using (hl.2 (2*m) (fun _ => v)).1
  have hp (ω : Field 2) : ω f ^ (2*m) ≤ (2 : ℝ) ^ (2*m) *
      ∑ i, ω (componentTest i (projectTest i f)) ^ (2*m) := by
    have ht := even_pow_sum_le (N := 2) (fun i => ω (componentTest i (projectTest i f))) m
    rw [← map_sum, sum_component_project] at ht
    simpa using ht
  have hsum := integrable_finsetSum (Finset.univ : Finset (Fin (2 : ℕ+)))
    (fun i _ => hint (componentTest i (projectTest i f)))
  refine (integral_mono (hint f) (hsum.const_mul _) hp).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun _ _ => hint _), add_mul, mul_assoc]
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc, show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
