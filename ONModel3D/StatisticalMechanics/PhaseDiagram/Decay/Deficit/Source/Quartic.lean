module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Ward
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Amplitude

/-! The Ward identities combined for three and four components. The rows outside of the
plane are controlled by the trace and the traceless part of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory
open QuantumFieldTheory.SpinField.Critical

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j k l : Fin N}
  {S : Finset Site} {v : Site → ℝ} {c t : ℝ}

theorem heat_scale {X : SpinConfiguration N → ℝ} (r : ℝ)
    (hX : ∫ σ, X σ * heat S v c t i j σ ∂ν.toMeasure = 0) :
    ∫ σ, (r * X σ) * heat S v c t i j σ ∂ν.toMeasure = 0 := by
  simp only [mul_assoc]
  rw [integral_const_mul, hX, mul_zero]

/-- A combination of the identities with a nonnegative rest. -/
theorem certify {F P X : SpinConfiguration N → ℝ} (cP : Continuous P) (cX : Continuous X)
    (hP : ∀ σ, 0 ≤ P σ) (hX : ∫ σ, X σ * heat S v c t i j σ ∂ν.toMeasure = 0)
    (e : ∀ σ, F σ = P σ + X σ) : 0 ≤ ∫ σ, F σ * heat S v c t i j σ ∂ν.toMeasure := by
  have h1 := mean_add (ν := ν) (F := fun σ => P σ * heat S v c t i j σ)
    (G := fun σ => X σ * heat S v c t i j σ) (by fun_prop) (by fun_prop)
  simp only [e, add_mul]
  rw [h1, hX, add_zero]
  exact integral_nonneg fun σ => mul_nonneg (hP σ) (heat_pos σ).le

theorem gram_trace (S : Finset Site) (v : Site → ℝ) (σ : SpinConfiguration N) :
    ∑ k, gram S v k k σ = ∑ x ∈ S, v x := by
  unfold gram
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.mul_sum]
  simp only [← sq, square_sum, mul_one]

/-- The identity of the fourth order for two axes outside of the plane. -/
theorem ward_quartic (hs : IsSpinSymmetric ν) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l) :
    ∫ σ, (4 * (rowSquare S v i j k σ + rowSquare S v i j l σ) *
        (gram S v k k σ + gram S v l l σ - (gram S v i i σ + gram S v j j σ)) -
      2 * t * ((rowSquare S v i j k σ + rowSquare S v i j l σ) ^ 2 +
        4 * (gram S v i k σ * gram S v j l σ - gram S v i l σ * gram S v j k σ) ^ 2)) *
          heat S v c t i j σ ∂ν.toMeasure = 0 := by
  have a1 := turn_mixed (S := S) (v := v) hik
  have a2 := turn_left (S := S) (v := v) hik hil.symm hkl.symm
  have a3 := turn_right (S := S) (v := v) hik hij.symm hjk
  have a4 := turn_other (S := S) (v := v) hik hij.symm hjk hil.symm hkl.symm
  have b1 := turn_mixed (S := S) (v := v) hjk
  have b2 := turn_left (S := S) (v := v) hjk hjl.symm hkl.symm
  have b3 := turn_right (S := S) (v := v) hjk hij hik
  have b4 := turn_other (S := S) (v := v) hjk hij hik hjl.symm hkl.symm
  have c1 := turn_mixed (S := S) (v := v) hil
  have c2 := turn_left (S := S) (v := v) hil hik.symm hkl
  have c3 := turn_right (S := S) (v := v) hil hij.symm hjl
  have c4 := turn_other (S := S) (v := v) hil hij.symm hjl hik.symm hkl
  have d1 := turn_mixed (S := S) (v := v) hjl
  have d2 := turn_left (S := S) (v := v) hjl hjk.symm hkl
  have d3 := turn_right (S := S) (v := v) hjl hij hil
  have d4 := turn_other (S := S) (v := v) hjl hij hil hjk.symm hkl
  rw [gram_comm S v k j] at a3
  rw [gram_comm S v k i, gram_comm S v j i] at b3
  rw [gram_comm S v l j] at c3
  rw [gram_comm S v l i, gram_comm S v j i] at d3
  rw [gram_comm S v l k] at c2 d2
  -- the entry `x` with its row neighbour `y`, column neighbour `z` and opposite `w`
  have build {a b : Fin N} {h : a ≠ b} {x y z w x' y' z' w' : SpinConfiguration N → ℝ}
      (hx : Turns h x x') (hy : Turns h y y') (hz : Turns h z z') (hw : Turns h w w') :=
    (hx.mul ((((hx.mul hx).add (hy.mul hy)).add (hz.mul hz)).add
      ((Turns.const h 3).mul (hw.mul hw)))).sub ((Turns.const h 2).mul (hy.mul (hz.mul hw)))
  have h1 := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hik hjk (build a1 a2 a3 a4)
    (by fun_prop) (by fun_prop) (build b1 b2 b3 b4) (by fun_prop) (by fun_prop)
  have h2 := ward_pair (S := S) (v := v) (c := c) (t := t) hs hij hil hjl (build c1 c2 c3 c4)
    (by fun_prop) (by fun_prop) (build d1 d2 d3 d4) (by fun_prop) (by fun_prop)
  refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_))
    (heat_add (by fun_prop) (by fun_prop) h1 h2)
  beta_reduce
  unfold rowSquare
  ring

/-- The bounds of the rows outside of the plane. -/
structure RowBound (ν : ProbabilityMeasure (SpinConfiguration N)) (S : Finset Site) (v : Site → ℝ)
    (c t : ℝ) (i j : Fin N) (ρ : SpinConfiguration N → ℝ) : Prop where
  first : ∫ σ, (N * level S v c i j σ - 2 * t * ρ σ) * heat S v c t i j σ ∂ν.toMeasure = 0
  second : 0 ≤ ∫ σ, (gapSquare S v i j σ + t * (√(gapSquare S v i j σ) * ρ σ) - 2 * ρ σ) *
    heat S v c t i j σ ∂ν.toMeasure
  fourth : 0 ≤ ∫ σ, (8 * level S v c i j σ ^ 2 + gapSquare S v i j σ / 4 - t ^ 2 * ρ σ ^ 2) *
    heat S v c t i j σ ∂ν.toMeasure

theorem gapSquare_nonneg (σ : SpinConfiguration N) : 0 ≤ gapSquare S v i j σ := by
  unfold gapSquare; positivity

theorem rowSquare_nonneg (σ : SpinConfiguration N) : 0 ≤ rowSquare S v i j k σ := by
  unfold rowSquare; positivity

theorem row_three (hs : IsSpinSymmetric ν) (hN : (N:ℝ) = 3) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hu : Finset.univ = ({i, j, k} : Finset (Fin N))) (ht : 0 ≤ t)
    (hc : c = 2 * (∑ x ∈ S, v x) / N) : RowBound ν S v c t i j (rowSquare S v i j k) := by
  have htr (σ : SpinConfiguration N) : 2 * gram S v k k σ - (gram S v i i σ + gram S v j j σ) =
      3 * level S v c i j σ := by
    have h1 := gram_trace S v σ
    rw [hu, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at h1
    rw [level, hc, hN, ← h1]
    ring
  have h1 := ward_first (S := S) (v := v) (c := c) (t := t) hs hij hik hjk
  have h2 := ward_second (S := S) (v := v) (c := c) (t := t) hs hij hik hjk
  have h3 := ward_third (S := S) (v := v) (c := c) (t := t) hs hij hik hjk
  have h4 := ward_fourth (S := S) (v := v) (c := c) (t := t) hs hij hik hjk
  refine ⟨?_, ?_, ?_⟩
  · simpa only [htr, hN] using h1
  · refine certify (P := fun σ => gapSquare S v i j σ / 2 +
      t * (√(gapSquare S v i j σ) * rowSquare S v i j k σ - 2 * twist S v i j k σ))
      (by fun_prop) (by fun_prop) (fun σ => ?_) (heat_scale (-1) h3) fun σ => by ring
    exact add_nonneg (div_nonneg (gapSquare_nonneg σ) zero_le_two)
      (mul_nonneg ht (sub_nonneg.mpr (twist_le σ)))
  · refine certify (P := fun σ => 7/2 * level S v c i j σ ^ 2 + 4 * rowSquare S v i j k σ)
      (by fun_prop) (by fun_prop) (fun σ => ?_) (heat_add (by fun_prop) (by fun_prop)
        (heat_add (by fun_prop) (by fun_prop) (heat_scale (3/2) h2) (heat_scale (-1/2) h3))
          (heat_scale (t/2) h4)) fun σ => ?_
    · have := rowSquare_nonneg (S := S) (v := v) (i := i) (j := j) (k := k) σ
      positivity
    · rw [show 4 * gram S v k k σ - 2 * (gram S v i i σ + gram S v j j σ) =
        2 * (2 * gram S v k k σ - (gram S v i i σ + gram S v j j σ)) by ring, htr]
      ring

theorem row_four (hs : IsSpinSymmetric ν) (hN : (N:ℝ) = 4) (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hil : i ≠ l) (hjl : j ≠ l) (hkl : k ≠ l)
    (hu : Finset.univ = ({i, j, k, l} : Finset (Fin N))) (ht : 0 ≤ t)
    (hc : c = 2 * (∑ x ∈ S, v x) / N) :
    RowBound ν S v c t i j (fun σ => rowSquare S v i j k σ + rowSquare S v i j l σ) := by
  have htr (σ : SpinConfiguration N) :
      gram S v k k σ + gram S v l l σ - (gram S v i i σ + gram S v j j σ) =
        2 * level S v c i j σ := by
    have h1 := gram_trace S v σ
    rw [hu, Finset.sum_insert (by simp [hij, hik, hil]), Finset.sum_insert (by simp [hjk, hjl]),
      Finset.sum_pair hkl] at h1
    rw [level, hc, hN, ← h1]
    ring
  have h1 := heat_add (by fun_prop) (by fun_prop)
    (ward_first (S := S) (v := v) (c := c) (t := t) hs hij hik hjk)
    (ward_first (S := S) (v := v) (c := c) (t := t) hs hij hil hjl)
  have h2 := heat_add (by fun_prop) (by fun_prop)
    (ward_second (S := S) (v := v) (c := c) (t := t) hs hij hik hjk)
    (ward_second (S := S) (v := v) (c := c) (t := t) hs hij hil hjl)
  have h3 := heat_add (by fun_prop) (by fun_prop)
    (ward_third (S := S) (v := v) (c := c) (t := t) hs hij hik hjk)
    (ward_third (S := S) (v := v) (c := c) (t := t) hs hij hil hjl)
  have h4 := ward_quartic (S := S) (v := v) (c := c) (t := t) hs hij hik hjk hil hjl hkl
  refine ⟨?_, ?_, ?_⟩
  · refine Eq.trans (integral_congr_ae (.of_forall fun σ => ?_)) h1
    beta_reduce
    rw [hN]
    linear_combination (-2 * heat S v c t i j σ) * htr σ
  · refine certify (P := fun σ => t * ((√(gapSquare S v i j σ) * rowSquare S v i j k σ -
      2 * twist S v i j k σ) + (√(gapSquare S v i j σ) * rowSquare S v i j l σ -
        2 * twist S v i j l σ)))
      (by fun_prop) (by fun_prop) (fun σ => ?_) (heat_scale (-1) h3) fun σ => by ring
    exact mul_nonneg ht (add_nonneg (sub_nonneg.mpr (twist_le σ)) (sub_nonneg.mpr (twist_le σ)))
  · refine certify (P := fun σ => 4 * (rowSquare S v i j k σ + rowSquare S v i j l σ) +
      gapSquare S v i j σ / 4 + 4 * t ^ 2 *
        (gram S v i k σ * gram S v j l σ - gram S v i l σ * gram S v j k σ) ^ 2)
      (by fun_prop) (by fun_prop) (fun σ => ?_) (heat_add (by fun_prop) (by fun_prop)
        (heat_scale 2 h2) (heat_scale (t/2) h4)) fun σ => ?_
    · have g1 := rowSquare_nonneg (S := S) (v := v) (i := i) (j := j) (k := k) σ
      have g2 := rowSquare_nonneg (S := S) (v := v) (i := i) (j := j) (k := l) σ
      have g3 := gapSquare_nonneg (S := S) (v := v) (i := i) (j := j) σ
      positivity
    · rw [htr]
      linear_combination (-4 * level S v c i j σ) * htr σ

/-- The rows for three and four components. -/
theorem exists_row (hs : IsSpinSymmetric ν) (h3 : 3 ≤ N.val) (h4 : N.val ≤ 4) (hij : i ≠ j)
    (S : Finset Site) (v : Site → ℝ) : ∃ ρ : SpinConfiguration N → ℝ, Continuous ρ ∧ (∀ σ, 0 ≤ ρ σ) ∧
      ∀ t, 0 ≤ t → RowBound ν S v (2 * (∑ x ∈ S, v x) / N) t i j ρ := by
  have hN : N = 3 ∨ N = 4 := by
    rcases (show N.val = 3 ∨ N.val = 4 by omega) with h | h
    · exact .inl (PNat.eq h)
    · exact .inr (PNat.eq h)
  rcases hN with rfl | rfl
  · obtain ⟨k, h1, h2, h3⟩ : ∃ k : Fin (3 : ℕ+), i ≠ k ∧ j ≠ k ∧ Finset.univ = {i, j, k} := by
      revert i j
      decide
    exact ⟨_, continuous_rowSquare S v i j k, fun σ => rowSquare_nonneg σ, fun t ht =>
      row_three hs (by norm_num) hij h1 h2 h3 ht rfl⟩
  · obtain ⟨k, l, h1, h2, h3, h4, h5, h6⟩ : ∃ k l : Fin (4 : ℕ+), i ≠ k ∧ j ≠ k ∧ i ≠ l ∧ j ≠ l ∧
        k ≠ l ∧ Finset.univ = {i, j, k, l} := by
      revert i j
      decide
    exact ⟨_, (continuous_rowSquare S v i j k).add (continuous_rowSquare S v i j l), fun σ =>
      add_nonneg (rowSquare_nonneg σ) (rowSquare_nonneg σ), fun t ht =>
        row_four hs (by norm_num) hij h1 h2 h3 h4 h5 h6 ht rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
