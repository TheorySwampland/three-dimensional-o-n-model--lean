module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Predict
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Gap

/-! Common constants of the predictions for all components, and the weight of a bilinear
reading against the square of a prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset Filter MeasureTheory
open Duration (Window window continuous_window)
open Ratio (wave)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem exists_other (hN : 2 ≤ N.val) (k : Fin N) : ∃ l : Fin N, k ≠ l := by
  by_contra! h
  have h1 : Fintype.card (Fin N) ≤ 1 := Fintype.card_le_one_iff.mpr fun a b => (h a).symm.trans (h b)
  rw [Fintype.card_fin] at h1
  omega

/-- The prediction with common constants. -/
theorem prediction_all (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν)
    (hq : Combine.Quadratic ν) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ ε : ℝ, 0 < ε → ∃ M m₀ : ℕ, ∀ m ≥ m₀,
      ∀ n ≥ m + M, ∀ (s : Bool) (k : Fin N), ∃ l : ℝ, |l| ≤ Λ ∧
        ∫ σ, (predict ν (2 ^ m) (half s n) k σ - l * predict ν (2 ^ m) (wave (m + 4)) k σ) ^ 2
          ∂ν.toMeasure ≤ ε * 2 ^ m := by
  choose o ho using exists_other hN
  choose Λ hΛ hp using fun k => prediction hN h (ho k) hq
  refine ⟨∑ k, Λ k, sum_nonneg fun k _ => hΛ k, fun ε hε => ?_⟩
  choose M m₀ hM using fun k => hp k ε hε
  refine ⟨∑ k, M k, ∑ k, m₀ k, fun m hm n hn s k => ?_⟩
  have h1 : M k ≤ ∑ k, M k := single_le_sum (f := M) (fun _ _ => Nat.zero_le _) (mem_univ k)
  have h2 : m₀ k ≤ ∑ k, m₀ k := single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (mem_univ k)
  obtain ⟨l, hl, hb⟩ := hM k m (by omega) n (by omega) s
  exact ⟨l, hl.trans (single_le_sum (f := Λ) (fun k _ => hΛ k) (mem_univ k)), hb⟩

theorem fourth_all (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) : ∃ C : ℝ, 0 < C ∧
    ∀ (l : ℕ) (k : Fin N), ∫ σ, comp (wave l) k σ ^ 4 ∂ν.toMeasure ≤ C * 4 ^ l := by
  choose o ho using exists_other hN
  choose C hC hp using fun k => comp_fourth h (ho k)
  have h0 : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, N.pos⟩, mem_univ _⟩
  refine ⟨∑ k, C k, sum_pos (fun k _ => hC k) h0, fun l k => (hp k l).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (single_le_sum (f := C) (fun k _ => (hC k).le) (mem_univ k))
    (by positivity)

/-- The Cauchy inequality in integrated form. -/
theorem weight_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q Y : Ω → ℝ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hQ : Integrable (fun ω => Q ω ^ 2) μ)
    (hY : Integrable (fun ω => Y ω ^ 4) μ) (h1 : ∫ ω, Q ω ^ 2 ∂μ ≤ A ^ 2)
    (h2 : ∫ ω, Y ω ^ 4 ∂μ ≤ B ^ 2) : ∫ ω, |Q ω| * Y ω ^ 2 ∂μ ≤ A * B := by
  have h3 (ω : Ω) : |Q ω| * Y ω ^ 2 ≤ B / (2 * A) * Q ω ^ 2 + A / (2 * B) * Y ω ^ 4 := by
    have h4 := sq_nonneg (B * |Q ω| - A * Y ω ^ 2)
    have h5 : (B * |Q ω| - A * Y ω ^ 2) ^ 2 = B ^ 2 * Q ω ^ 2 - 2 * A * B * (|Q ω| * Y ω ^ 2) +
        A ^ 2 * Y ω ^ 4 := by rw [← sq_abs (Q ω)]; ring
    rw [h5] at h4
    have h6 : B / (2 * A) * Q ω ^ 2 + A / (2 * B) * Y ω ^ 4 =
        (B ^ 2 * Q ω ^ 2 + A ^ 2 * Y ω ^ 4) / (2 * A * B) := by field_simp
    rw [h6, le_div_iff₀ (by positivity)]
    linarith
  have i1 := hQ.const_mul (B / (2 * A))
  have i2 := hY.const_mul (A / (2 * B))
  refine (integral_mono_of_nonneg (.of_forall fun ω => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (i1.add i2) (.of_forall h3)).trans ?_
  rw [integral_add' i1 i2, integral_const_mul, integral_const_mul]
  calc _ ≤ B / (2 * A) * A ^ 2 + A / (2 * B) * B ^ 2 := by gcongr
    _ = A * B := by field_simp; ring

/-- A prediction is bounded and measurable. -/
theorem predict_bounded (r : ℕ) (w : Window) (k : Fin N) :
    AEStronglyMeasurable (predict ν r w k) ν.toMeasure ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ᵐ σ ∂ν.toMeasure, |predict ν r w k σ| ≤ R := by
  refine ⟨integrable_condExp.aestronglyMeasurable, ?_⟩
  obtain ⟨R, hR⟩ := (isCompact_univ (X := SpinConfiguration N)).exists_bound_of_continuousOn
    (continuous_comp w k).continuousOn
  have h1 : ∀ᵐ σ ∂ν.toMeasure, |comp w k σ| ≤ |R| := .of_forall fun σ =>
    (hR σ (Set.mem_univ σ)).trans (le_abs_self R)
  exact ⟨|R|, abs_nonneg _, ae_bdd_abs_condExp_of_ae_bdd_abs (m := sight N r) h1⟩

theorem predict_fourth (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) : ∃ C : ℝ, 0 < C ∧
    ∀ (r l : ℕ) (k : Fin N), ∫ σ, predict ν r (wave l) k σ ^ 4 ∂ν.toMeasure ≤ (C * 2 ^ l) ^ 2 := by
  obtain ⟨C, hC, h1⟩ := fourth_all hN h
  refine ⟨√C, Real.sqrt_pos.mpr hC, fun r l k => ?_⟩
  have hi : Integrable (fun σ => ‖comp (wave l) k σ‖ ^ (4:ℝ)) ν.toMeasure :=
    (((continuous_comp (wave l) k).norm).rpow_const fun _ => .inr
      (by norm_num)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h2 := integral_norm_condExp_rpow_le (m := sight N r) (by norm_num : (1:ℝ) ≤ 4) hi
  have e (x : ℝ) : ‖x‖ ^ (4:ℝ) = x ^ 4 := by
    rw [show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs]
    exact Even.pow_abs (by decide) x
  simp only [e] at h2
  refine h2.trans ((h1 l k).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt hC.le, ← pow_mul, mul_comm l 2, pow_mul]
  norm_num

/-- The weight in `Domination` of a bilinear reading of mean square `A ^ 2`. -/
theorem weight_predict {r : ℕ} {w Z : Window} {k : Fin N} {Q : SpinConfiguration N → ℝ}
    (hQ : Continuous Q) {l Λ A B E : ℝ} (hl : |l| ≤ Λ) (hA : 0 < A) (hB : 0 < B)
    (h1 : ∫ σ, Q σ ^ 2 ∂ν.toMeasure ≤ A ^ 2)
    (h2 : ∫ σ, predict ν r Z k σ ^ 4 ∂ν.toMeasure ≤ B ^ 2)
    (h3 : ∫ σ, (predict ν r w k σ - l * predict ν r Z k σ) ^ 2 ∂ν.toMeasure ≤ E) :
    Integrable (fun σ => min 1 |Q σ| * predict ν r w k σ ^ 2) ν.toMeasure ∧
      ∫ σ, min 1 |Q σ| * predict ν r w k σ ^ 2 ∂ν.toMeasure ≤ 2 * Λ ^ 2 * (A * B) + 2 * E := by
  obtain ⟨mw, R, hR, hw⟩ := predict_bounded (ν := ν) r w k
  obtain ⟨mZ, S, hS, hZ⟩ := predict_bounded (ν := ν) r Z k
  have hQ2 : Integrable (fun σ => Q σ ^ 2) ν.toMeasure :=
    (hQ.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hmin : Continuous fun σ => min 1 |Q σ| := continuous_const.min hQ.abs
  have i1 : Integrable (fun σ => min 1 |Q σ| * predict ν r w k σ ^ 2) ν.toMeasure := by
    refine Integrable.of_bound (hmin.aestronglyMeasurable.mul (mw.pow 2)) (R ^ 2)
      (hw.mono fun σ hσ => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg
      (le_min zero_le_one (abs_nonneg _))]
    calc _ ≤ 1 * R ^ 2 := mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (abs_nonneg _) hσ 2)
          (by positivity) zero_le_one
      _ = _ := one_mul _
  have i2 : Integrable (fun σ => predict ν r Z k σ ^ 4) ν.toMeasure :=
    Integrable.of_bound (mZ.pow 4) (S ^ 4) (hZ.mono fun σ hσ => by
      rw [norm_pow, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 4)
  have i3 : Integrable (fun σ => |Q σ| * predict ν r Z k σ ^ 2) ν.toMeasure := by
    obtain ⟨T, hT⟩ := (isCompact_univ (X := SpinConfiguration N)).exists_bound_of_continuousOn
      hQ.continuousOn
    refine Integrable.of_bound (hQ.abs.aestronglyMeasurable.mul (mZ.pow 2)) (T * S ^ 2)
      (hZ.mono fun σ hσ => ?_)
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
    have := hT σ (Set.mem_univ σ)
    rw [Real.norm_eq_abs] at this
    exact mul_le_mul this (pow_le_pow_left₀ (abs_nonneg _) hσ 2) (by positivity)
      ((abs_nonneg _).trans this)
  have i4 : Integrable (fun σ => (predict ν r w k σ - l * predict ν r Z k σ) ^ 2) ν.toMeasure := by
    refine Integrable.of_bound ((mw.sub (mZ.const_mul l)).pow 2) ((R + Λ * S) ^ 2) ?_
    filter_upwards [hw, hZ] with σ a1 a2
    rw [norm_pow, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add a1 ?_)) 2
    rw [abs_mul]
    exact mul_le_mul hl a2 (abs_nonneg _) ((abs_nonneg _).trans hl)
  refine ⟨i1, ?_⟩
  have h4 := weight_le hA hB hQ2 i2 h1 h2
  calc _ ≤ ∫ σ, (2 * Λ ^ 2 * (|Q σ| * predict ν r Z k σ ^ 2) +
        2 * (predict ν r w k σ - l * predict ν r Z k σ) ^ 2) ∂ν.toMeasure := by
        refine integral_mono i1 ((i3.const_mul _).add (i4.const_mul 2)) fun σ => ?_
        dsimp only
        set x := predict ν r w k σ
        set y := predict ν r Z k σ
        have g0 : 0 ≤ min 1 |Q σ| := le_min zero_le_one (abs_nonneg _)
        have g1 : x ^ 2 ≤ 2 * (l * y) ^ 2 + 2 * (x - l * y) ^ 2 := by
          nlinarith [sq_nonneg (2 * (l * y) - x)]
        have g2 : (l * y) ^ 2 ≤ Λ ^ 2 * y ^ 2 := by
          rw [mul_pow, ← sq_abs l]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hl 2) (sq_nonneg _)
        have g3 : min 1 |Q σ| * (l * y) ^ 2 ≤ |Q σ| * (Λ ^ 2 * y ^ 2) :=
          mul_le_mul (min_le_right _ _) g2 (sq_nonneg _) (abs_nonneg _)
        have g4 : min 1 |Q σ| * (x - l * y) ^ 2 ≤ 1 * (x - l * y) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        have g5 := mul_le_mul_of_nonneg_left g1 g0
        linarith
    _ = 2 * Λ ^ 2 * ∫ σ, |Q σ| * predict ν r Z k σ ^ 2 ∂ν.toMeasure +
          2 * ∫ σ, (predict ν r w k σ - l * predict ν r Z k σ) ^ 2 ∂ν.toMeasure := by
        rw [integral_add (i3.const_mul _) (i4.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h4 (by positivity))
        (mul_le_mul_of_nonneg_left h3 zero_le_two)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
