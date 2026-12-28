module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Window

/-!
# Products of signed magnetic windows

Window centers, support radii, amplitudes and spin coordinates can all
vary separately. A bound for one normalized window of the full degree
controls the product, even if several windows coincide.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

namespace SmallWindow

theorem product_even_le {n : ℕ} (k : ℕ) {f : Fin n → SpinConfiguration 2 → ℝ}
    (hf : ∀ i, Continuous (f i)) {L : ℝ}
    (he : ∀ i, (∫ σ, |f i σ| ^ (2 * (k * n)) ∂ν.toMeasure) ≤ L) :
    (∫ σ, |∏ i, f i σ| ^ (2 * k) ∂ν.toMeasure) ≤ 1 + n * L := by
  by_cases hn : n = 0
  · subst n
    simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hi (i : Fin n) :
      Integrable (fun σ => |f i σ| ^ (2 * (k * n))) ν.toMeasure :=
    ((hf i).abs.pow _).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun σ => pow_nonneg (abs_nonneg _) _)
    (integrable_finsetSum Finset.univ (fun i _ => hi i)) ?_).trans ?_
  · filter_upwards with σ
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => |f i σ|)
      Finset.univ_nonempty
    calc
      |∏ i, f i σ| ^ (2 * k) = ∏ i, |f i σ| ^ (2 * k) := by
        rw [Finset.abs_prod, Finset.prod_pow]
      _ ≤ ∏ _ : Fin n, |f b σ| ^ (2 * k) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity)
          (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (hmax i hi) _)
      _ = |f b σ| ^ (2 * (k * n)) := by rw [Fin.prod_const, ← pow_mul, Nat.mul_assoc]
      _ ≤ ∑ i, |f i σ| ^ (2 * (k * n)) :=
        Finset.single_le_sum (fun i _ => pow_nonneg (abs_nonneg (f i σ)) (2 * (k * n))) hb
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact le_add_of_nonneg_left zero_le_one

end SmallWindow

/-- Uniform mixed even moment bound, with no separation hypothesis and
with a separate amplitude and center for each leg. -/
theorem small_window_product_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n k : ℕ) {d R : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ u : Fin n → ℝ, ∀ x : Fin n → Site,
      ∀ Y : Fin n → Finset Site, ∀ g : Fin n → Site → ℝ, ∀ l : Fin n → Fin (2 : ℕ+).val, ∀ A : Fin n → ℝ,
      (∀ i, a.val ≤ u i) → (∀ i, u i ≤ 1) → (∀ i, 0 ≤ A i) →
      (∀ i y, y ∈ Y i → |g i y| ≤ A i) →
      (∀ i y, y ∈ Y i → a.val * ‖y - x i‖ ≤ R * u i) →
      (∫ σ, |∏ i, ∑ y ∈ Y i, a.val ^ 3 * (z a).val * g i y * (σ y).val (l i)| ^ (2*k)
        ∂ν.toMeasure) ≤ C * (∏ i, A i * (u i) ^ (3 - d)) ^ (2*k) := by
  obtain ⟨L, hL, he⟩ := small_window_bound hν hS h (k * n) hd hd' hR
  refine ⟨1 + n * L, by positivity, ?_⟩
  filter_upwards [he] with a ha u x Y g l A hu hu' hA hg hs
  let v (i : Fin n) := (u i) ^ (3 - d)
  have hv (i : Fin n) : 0 < v i := Real.rpow_pos_of_pos (a.property.trans_le (hu i)) _
  let g' (i : Fin n) (y : Site) := g i y / A i
  have hg' (i : Fin n) (y : Site) (hy : y ∈ Y i) : |g' i y| ≤ 1 := by
    by_cases hi : A i = 0
    · simp [g', hi]
    have hAi : 0 < A i := lt_of_le_of_ne (hA i) (Ne.symm hi)
    dsimp only [g']
    rw [abs_div, abs_of_pos hAi]
    exact (div_le_one hAi).mpr (hg i y hy)
  have heq (i : Fin n) (y : Site) (hy : y ∈ Y i) : A i * g' i y = g i y := by
    by_cases hi : A i = 0
    · rw [hi, zero_mul]
      exact (abs_nonpos_iff.mp ((hg i y hy).trans_eq hi)).symm
    exact mul_div_cancel₀ _ hi
  let c (i : Fin n) (y : Site) := a.val ^ 3 * (z a).val * g' i y
  let f (i : Fin n) (σ : SpinConfiguration 2) :=
    (∑ y ∈ Y i, c i y * (σ y).val (l i)) / v i
  have hf (i : Fin n) : Continuous (f i) := by
    simpa only [weightedSpin_apply] using
      (continuous_weightedSpin_apply 2 (Y i) (c i) (l i)).div_const (v i)
  have hb (i : Fin n) : (∫ σ, |f i σ| ^ (2 * (k * n)) ∂ν.toMeasure) ≤ L := by
    simp only [f, abs_div, abs_of_pos (hv i), div_pow, integral_div]
    exact (div_le_iff₀ (pow_pos (hv i) _)).mpr (ha (u i) (x i) (Y i)
      (g' i) (l i) (hu i) (hu' i) (hg' i) (hs i))
  have hprod (σ : SpinConfiguration 2) :
      (∏ i, ∑ y ∈ Y i, a.val ^ 3 * (z a).val * g i y * (σ y).val (l i)) =
        (∏ i, f i σ) * (∏ i, A i * v i) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [mul_comm (A i), ← mul_assoc, div_mul_cancel₀ _ (hv i).ne', Finset.sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    dsimp only [c]
    rw [← heq i y hy]
    ring
  simp only [hprod, abs_mul, mul_pow, (even_two_mul k).pow_abs, integral_mul_const]
  exact mul_le_mul_of_nonneg_right
    (by simpa only [(even_two_mul k).pow_abs] using SmallWindow.product_even_le k hf hb)
    ((even_two_mul k).pow_nonneg _)

/-- Common-center square estimate, allowing zero amplitudes. -/
theorem small_window_mixed_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n : ℕ) {d R : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a : Spacing in atBot, ∀ u : Fin n → ℝ, ∀ x : Site,
      ∀ Y : Fin n → Finset Site, ∀ g : Fin n → Site → ℝ, ∀ l : Fin n → Fin 2, ∀ A : Fin n → ℝ,
      (∀ i, a.val ≤ u i) → (∀ i, u i ≤ 1) → (∀ i, 0 ≤ A i) →
      (∀ i y, y ∈ Y i → |g i y| ≤ A i) →
      (∀ i y, y ∈ Y i → a.val * ‖y - x‖ ≤ R * u i) →
      (∫ σ, |∏ i, ∑ y ∈ Y i, a.val ^ 3 * (z a).val * g i y * (σ y).val (l i)| ^ 2
        ∂ν.toMeasure) ≤ C * (∏ i, A i * (u i) ^ (3 - d)) ^ 2 := by
  obtain ⟨C, hC, he⟩ := small_window_product_bound hν hS h n 1 hd hd' hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with a ha u x Y g l A
  exact ha u (fun _ => x) Y g l A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
